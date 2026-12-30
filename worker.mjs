import WebSocket from 'ws';
import { spawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import dns from 'node:dns';
import https from 'node:https';
import net from 'node:net';
import { mkdtemp, mkdir, writeFile, readFile, rm, stat } from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import zlib from 'node:zlib';

const IDLE_MS = 10 * 60 * 1000;
const MAX_LIFETIME_MS = 320 * 60 * 1000; // stop before the 350 minute job limit
const BUILD_TIMEOUT_MS = 15 * 60 * 1000;
const MAX_ICON_BYTES = 2 * 1024 * 1024;
const JAVA_PACKAGE = 'com.webviewbuilder.app'; // code namespace; the app's ID is the requested packageName

const { WS_URL, WS_TOKEN, GH_TOKEN, GH_REPOSITORY, GITHUB_SHA } = process.env;

/** An error whose message is safe to send to the VPS. */
class BuildError extends Error {}

let ws;
let current = null; // { id, controller }
let idleTimer;
let draining = false;
let stopping = false;

const log = (message) => console.log(`[${new Date().toISOString()}] ${message}`);

function send(payload) {
  if (ws?.readyState !== WebSocket.OPEN) return false;
  ws.send(JSON.stringify(payload), (err) => err && log('WebSocket send failed'));
  return true;
}

const progress = (id, message, value) => send({ type: 'build_progress', id, message, progress: value });
const failed = (id, error) => send({ type: 'build_failed', id, error });

/* ---------- Validation ---------- */

const JAVA_KEYWORDS = new Set(('abstract assert boolean break byte case catch char class const continue default do double ' +
  'else enum extends final finally float for goto if implements import instanceof int interface long native new package ' +
  'private protected public return short static strictfp super switch synchronized this throw throws transient try void ' +
  'volatile while true false null').split(' '));

function parseUrl(value, field, protocols) {
  if (typeof value !== 'string' || value.length > 2048 || /[\s\u0000-\u001f\\]/.test(value) || !/^https?:\/\//i.test(value)) {
    throw new BuildError(`Invalid ${field}`);
  }
  let url;
  try { url = new URL(value); } catch { throw new BuildError(`Invalid ${field}`); }
  const host = url.hostname;
  if (!protocols.includes(url.protocol) || url.username || url.password ||
      !(host.includes('.') || host.startsWith('[')) || host.endsWith('.localhost')) {
    throw new BuildError(`Invalid ${field}`);
  }
  return url;
}

function bool(request, key, fallback) {
  const value = request[key];
  if (value === undefined) return fallback;
  if (typeof value !== 'boolean') throw new BuildError(`${key} must be true or false`);
  return value;
}

function validate(request) {
  const url = parseUrl(request.url, 'url', ['http:', 'https:']);

  if (typeof request.appName !== 'string') throw new BuildError('appName is required');
  const appName = request.appName.trim().replace(/ +/g, ' ');
  if (!appName || appName.length > 50 || /[\p{Cc}\p{Cs}\u2028\u2029\uFFFE\uFFFF]/u.test(appName)) {
    throw new BuildError('appName must be 1-50 printable characters');
  }

  const packageName = request.packageName;
  if (typeof packageName !== 'string' || packageName.length > 150 ||
      !/^[a-zA-Z][a-zA-Z0-9_]*(\.[a-zA-Z][a-zA-Z0-9_]*)+$/.test(packageName) ||
      packageName.split('.').some((part) => JAVA_KEYWORDS.has(part))) {
    throw new BuildError('Invalid packageName');
  }

  const orientation = request.orientation ?? 'auto';
  if (!['portrait', 'landscape', 'auto'].includes(orientation)) {
    throw new BuildError('orientation must be portrait, landscape or auto');
  }

  const iconUrl = request.iconUrl ? parseUrl(request.iconUrl, 'iconUrl', ['https:']).href : null;

  return {
    url: url.href, appName, packageName, orientation, iconUrl,
    fullscreen: bool(request, 'fullscreen', false),
    pullToRefresh: bool(request, 'pullToRefresh', false),
    externalLinks: bool(request, 'externalLinks', true),
    notifications: bool(request, 'notifications', false),
  };
}

/* ---------- Safe icon download ---------- */

const blocked = new net.BlockList();
for (const [ip, bits] of [['0.0.0.0', 8], ['10.0.0.0', 8], ['100.64.0.0', 10], ['127.0.0.0', 8], ['169.254.0.0', 16],
  ['172.16.0.0', 12], ['192.0.0.0', 24], ['192.168.0.0', 16], ['198.18.0.0', 15], ['224.0.0.0', 3]]) {
  blocked.addSubnet(ip, bits, 'ipv4');
}
const globalV6 = new net.BlockList();
globalV6.addSubnet('2000::', 3, 'ipv6');

function isPublicIp(address) {
  const family = net.isIP(address);
  if (family === 4) return !blocked.check(address, 'ipv4');
  return family === 6 && globalV6.check(address, 'ipv6') && !address.toLowerCase().startsWith('2002:');
}

// Validates the address actually used for the connection (prevents DNS rebinding).
function safeLookup(hostname, options, callback) {
  dns.lookup(hostname, { ...options, all: true }, (err, addresses) => {
    if (err) return callback(err);
    if (!addresses.length || !addresses.every((a) => isPublicIp(a.address))) {
      return callback(new Error('Blocked address'));
    }
    if (options.all) return callback(null, addresses);
    callback(null, addresses[0].address, addresses[0].family);
  });
}

function getOnce(url, signal) {
  return new Promise((resolve, reject) => {
    const host = url.hostname.replace(/^\[|\]$/g, '');
    if (url.protocol !== 'https:' || (net.isIP(host) && !isPublicIp(host))) {
      return reject(new BuildError('iconUrl points to a blocked address'));
    }
    const options = { lookup: safeLookup, signal: AbortSignal.any([signal, AbortSignal.timeout(20000)]) };
    https.get(url, options, (res) => {
      if ([301, 302, 303, 307, 308].includes(res.statusCode) && res.headers.location) {
        res.destroy();
        return resolve({ redirect: res.headers.location });
      }
      if (res.statusCode !== 200) {
        res.destroy();
        return reject(new BuildError(`Icon download failed (HTTP ${res.statusCode})`));
      }
      const chunks = [];
      let size = 0;
      res.on('data', (chunk) => {
        size += chunk.length;
        if (size > MAX_ICON_BYTES) res.destroy(new BuildError('Icon is larger than 2 MB'));
        else chunks.push(chunk);
      });
      res.on('error', reject);
      res.on('end', () => resolve({ body: Buffer.concat(chunks) }));
    }).on('error', reject);
  });
}

function checkPng(data) {
  const bad = () => { throw new BuildError('Icon must be a valid PNG, at most 2048x2048'); };
  if (data.length < 45 || data.subarray(0, 8).toString('hex') !== '89504e470d0a1a0a') bad();
  let offset = 8;
  let hasData = false;
  while (offset + 12 <= data.length) {
    const length = data.readUInt32BE(offset);
    const end = offset + 12 + length;
    if (end > data.length) bad();
    const type = data.toString('ascii', offset + 4, offset + 8);
    if (zlib.crc32(data.subarray(offset + 4, end - 4)) !== data.readUInt32BE(end - 4)) bad();
    if (offset === 8) {
      if (type !== 'IHDR' || length !== 13) bad();
      const width = data.readUInt32BE(16);
      const height = data.readUInt32BE(20);
      if (!width || !height || width > 2048 || height > 2048) bad();
    }
    if (type === 'IDAT') hasData = true;
    if (type === 'IEND') return hasData ? data.subarray(0, end) : bad();
    offset = end;
  }
  return bad();
}

async function downloadIcon(iconUrl, signal) {
  let url = new URL(iconUrl);
  try {
    for (let hop = 0; hop <= 3; hop++) {
      const result = await getOnce(url, signal);
      if (result.body) return checkPng(result.body);
      url = new URL(result.redirect, url);
    }
  } catch (err) {
    if (err instanceof BuildError) throw err;
    throw new BuildError('Icon download failed');
  }
  throw new BuildError('Icon download redirected too many times');
}

/* ---------- Android project ---------- */

const xml = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const androidString = (s) => xml(s.replace(/\\/g, '\\\\').replace(/['"]/g, '\\$&').replace(/^[@?]/, '\\$&'));

const MAIN_ACTIVITY = `package ${JAVA_PACKAGE};

import android.Manifest;
import android.app.Activity;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.graphics.Bitmap;
import android.graphics.Color;
import android.graphics.Insets;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.view.Gravity;
import android.view.View;
import android.view.WindowInsets;
import android.view.WindowInsetsController;
import android.webkit.WebChromeClient;
import android.webkit.WebResourceError;
import android.webkit.WebResourceRequest;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.FrameLayout;
import android.widget.ProgressBar;
import android.widget.Toast;
import androidx.swiperefreshlayout.widget.SwipeRefreshLayout;
import org.json.JSONObject;
import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;

public class MainActivity extends Activity {
    private WebView web;
    private SwipeRefreshLayout refresh;
    private ProgressBar bar;
    private boolean fullscreen;
    private boolean externalLinks;
    private String homeHost;

    @Override
    protected void onCreate(Bundle state) {
        super.onCreate(state);
        JSONObject config = readConfig();
        String startUrl = config.optString("url");
        fullscreen = config.optBoolean("fullscreen");
        externalLinks = config.optBoolean("externalLinks");
        homeHost = host(Uri.parse(startUrl));

        FrameLayout root = new FrameLayout(this);
        root.setBackgroundColor(fullscreen ? Color.BLACK : Color.WHITE);
        web = new WebView(this);
        refresh = new SwipeRefreshLayout(this);
        refresh.addView(web);
        refresh.setEnabled(config.optBoolean("pullToRefresh"));
        refresh.setOnChildScrollUpCallback((parent, child) -> web.getScrollY() > 0);
        refresh.setOnRefreshListener(() -> web.reload());
        root.addView(refresh);
        bar = new ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal);
        root.addView(bar, new FrameLayout.LayoutParams(-1, 12, Gravity.TOP));
        setContentView(root);
        applyInsets(root);

        WebSettings settings = web.getSettings();
        settings.setJavaScriptEnabled(true);
        settings.setDomStorageEnabled(true);
        settings.setAllowFileAccess(false);
        settings.setAllowContentAccess(false);
        settings.setUseWideViewPort(true);
        settings.setLoadWithOverviewMode(true);

        web.setWebChromeClient(new WebChromeClient() {
            @Override
            public void onProgressChanged(WebView view, int value) {
                bar.setProgress(value);
                bar.setVisibility(value < 100 ? View.VISIBLE : View.GONE);
            }
        });
        web.setWebViewClient(new WebViewClient() {
            @Override
            public boolean shouldOverrideUrlLoading(WebView view, WebResourceRequest request) {
                return handleLink(request);
            }

            @Override
            public void onPageStarted(WebView view, String url, Bitmap icon) {
                bar.setVisibility(View.VISIBLE);
            }

            @Override
            public void onPageFinished(WebView view, String url) {
                bar.setVisibility(View.GONE);
                refresh.setRefreshing(false);
            }

            @Override
            public void onReceivedError(WebView view, WebResourceRequest request, WebResourceError error) {
                if (request.isForMainFrame()) {
                    refresh.setRefreshing(false);
                    Toast.makeText(MainActivity.this, "Page failed to load. Check your connection.", Toast.LENGTH_LONG).show();
                }
            }
        });

        if (state == null || web.restoreState(state) == null) web.loadUrl(startUrl);

        if (config.optBoolean("notifications") && Build.VERSION.SDK_INT >= 33
                && checkSelfPermission(Manifest.permission.POST_NOTIFICATIONS) != PackageManager.PERMISSION_GRANTED) {
            requestPermissions(new String[] { Manifest.permission.POST_NOTIFICATIONS }, 1);
        }
    }

    private JSONObject readConfig() {
        try (InputStream in = getAssets().open("config.json")) {
            ByteArrayOutputStream out = new ByteArrayOutputStream();
            byte[] buffer = new byte[4096];
            for (int n; (n = in.read(buffer)) > 0; ) out.write(buffer, 0, n);
            return new JSONObject(new String(out.toByteArray(), StandardCharsets.UTF_8));
        } catch (Exception e) {
            throw new IllegalStateException("Missing app configuration", e);
        }
    }

    private static String host(Uri uri) {
        String host = uri.getHost() == null ? "" : uri.getHost().toLowerCase();
        return host.startsWith("www.") ? host.substring(4) : host;
    }

    private boolean handleLink(WebResourceRequest request) {
        Uri uri = request.getUrl();
        String scheme = uri.getScheme() == null ? "" : uri.getScheme().toLowerCase();
        if (scheme.equals("http") || scheme.equals("https")) {
            boolean clicked = request.hasGesture() && !(Build.VERSION.SDK_INT >= 24 && request.isRedirect());
            if (!externalLinks || !request.isForMainFrame() || !clicked || host(uri).equals(homeHost)) return false;
            open(uri);
        } else if (Arrays.asList("mailto", "tel", "sms", "geo", "market", "whatsapp", "upi").contains(scheme)) {
            open(uri);
        }
        return true;
    }

    private void open(Uri uri) {
        try {
            startActivity(new Intent(Intent.ACTION_VIEW, uri));
        } catch (Exception e) {
            Toast.makeText(this, "No app can open this link", Toast.LENGTH_SHORT).show();
        }
    }

    // Android 15 draws apps edge to edge, so keep content clear of system bars and the keyboard.
    private void applyInsets(View root) {
        if (Build.VERSION.SDK_INT < 30) return;
        root.setOnApplyWindowInsetsListener((view, insets) -> {
            int types = fullscreen ? WindowInsets.Type.ime()
                    : WindowInsets.Type.systemBars() | WindowInsets.Type.displayCutout() | WindowInsets.Type.ime();
            Insets i = insets.getInsets(types);
            view.setPadding(i.left, i.top, i.right, i.bottom);
            return WindowInsets.CONSUMED;
        });
        WindowInsetsController controller = getWindow().getInsetsController();
        if (controller != null && !fullscreen) {
            int light = WindowInsetsController.APPEARANCE_LIGHT_STATUS_BARS
                    | WindowInsetsController.APPEARANCE_LIGHT_NAVIGATION_BARS;
            controller.setSystemBarsAppearance(light, light);
        }
    }

    @Override
    public void onWindowFocusChanged(boolean hasFocus) {
        super.onWindowFocusChanged(hasFocus);
        if (!hasFocus || !fullscreen) return;
        if (Build.VERSION.SDK_INT >= 30) {
            WindowInsetsController controller = getWindow().getInsetsController();
            if (controller != null) {
                controller.setSystemBarsBehavior(WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE);
                controller.hide(WindowInsets.Type.systemBars());
            }
        } else {
            getWindow().getDecorView().setSystemUiVisibility(View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
                    | View.SYSTEM_UI_FLAG_FULLSCREEN | View.SYSTEM_UI_FLAG_HIDE_NAVIGATION
                    | View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN | View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION
                    | View.SYSTEM_UI_FLAG_LAYOUT_STABLE);
        }
    }

    @Override
    public void onBackPressed() {
        if (web.canGoBack()) web.goBack();
        else super.onBackPressed();
    }

    @Override
    protected void onSaveInstanceState(Bundle state) {
        super.onSaveInstanceState(state);
        web.saveState(state);
    }

    @Override
    protected void onDestroy() {
        web.destroy();
        super.onDestroy();
    }
}
`;

const DEFAULT_ICON = `<?xml version="1.0" encoding="utf-8"?>
<vector xmlns:android="http://schemas.android.com/apk/res/android"
    android:width="108dp" android:height="108dp" android:viewportWidth="108" android:viewportHeight="108">
    <path android:fillColor="#2563EB" android:pathData="M0,0h108v108h-108z"/>
    <path android:fillColor="#00000000" android:strokeColor="#FFFFFF" android:strokeWidth="5"
        android:pathData="M54,24a30,30 0,1 0,0.1 0z M24,54h60 M54,24c-20,18 -20,42 0,60 M54,24c20,18 20,42 0,60"/>
</vector>
`;

function projectFiles(config, icon) {
  const screen = { portrait: 'portrait', landscape: 'landscape', auto: 'unspecified' }[config.orientation];
  const permissions = ['INTERNET', ...(config.notifications ? ['POST_NOTIFICATIONS'] : [])]
    .map((p) => `    <uses-permission android:name="android.permission.${p}" />`).join('\n');
  const source = `app/src/main/java/${JAVA_PACKAGE.replaceAll('.', '/')}`;

  return {
    'settings.gradle': `pluginManagement {
    repositories { google(); mavenCentral(); gradlePluginPortal() }
}
dependencyResolutionManagement {
    repositoriesMode.set(RepositoriesMode.FAIL_ON_PROJECT_REPOS)
    repositories { google(); mavenCentral() }
}
rootProject.name = 'webview-app'
include ':app'
`,
    'build.gradle': `plugins {
    id 'com.android.application' version '8.7.3' apply false
}
`,
    'gradle.properties': 'org.gradle.jvmargs=-Xmx2048m -Dfile.encoding=UTF-8\nandroid.useAndroidX=true\n',
    'app/build.gradle': `plugins {
    id 'com.android.application'
}
android {
    namespace '${JAVA_PACKAGE}'
    compileSdk 35
    buildToolsVersion '35.0.0'
    defaultConfig {
        applicationId '${config.packageName}'
        minSdk 24
        targetSdk 35
        versionCode ${Math.floor(Date.now() / 1000)}
        versionName '1.0'
    }
    compileOptions {
        sourceCompatibility JavaVersion.VERSION_17
        targetCompatibility JavaVersion.VERSION_17
    }
    buildTypes {
        release {
            minifyEnabled false
            // Auto-generated debug key: Android refuses to install unsigned APKs.
            signingConfig signingConfigs.debug
        }
    }
    lint { checkReleaseBuilds false }
}
dependencies {
    implementation 'androidx.swiperefreshlayout:swiperefreshlayout:1.1.0'
}
`,
    'app/src/main/AndroidManifest.xml': `<?xml version="1.0" encoding="utf-8"?>
<manifest xmlns:android="http://schemas.android.com/apk/res/android">
${permissions}
    <application
        android:allowBackup="false"
        android:icon="@drawable/ic_launcher"
        android:label="@string/app_name"
        android:usesCleartextTraffic="${config.url.startsWith('http:')}"
        android:theme="@android:style/Theme.Material.Light.NoActionBar">
        <activity
            android:name="${JAVA_PACKAGE}.MainActivity"
            android:configChanges="orientation|screenSize|smallestScreenSize|screenLayout|keyboardHidden|uiMode"
            android:screenOrientation="${screen}"
            android:windowSoftInputMode="adjustResize"
            android:exported="true">
            <intent-filter>
                <action android:name="android.intent.action.MAIN" />
                <category android:name="android.intent.category.LAUNCHER" />
            </intent-filter>
        </activity>
    </application>
</manifest>
`,
    'app/src/main/res/values/strings.xml': `<?xml version="1.0" encoding="utf-8"?>
<resources>
    <string name="app_name" formatted="false">${androidString(config.appName)}</string>
</resources>
`,
    'app/src/main/assets/config.json': JSON.stringify(config),
    [`${source}/MainActivity.java`]: MAIN_ACTIVITY,
    ...(icon
      ? { 'app/src/main/res/drawable-nodpi/ic_launcher.png': icon }
      : { 'app/src/main/res/drawable/ic_launcher.xml': DEFAULT_ICON }),
  };
}

/* ---------- Gradle ---------- */

function runGradle(cwd, signal) {
  // Never expose secrets to the build process.
  const env = Object.fromEntries(Object.entries(process.env)
    .filter(([key]) => !/TOKEN|SECRET|^WS_|^ACTIONS_/.test(key)));
  return new Promise((resolve, reject) => {
    if (signal.aborted) return reject(new BuildError('Build cancelled'));
    const child = spawn('gradle', [':app:assembleRelease', '--no-daemon', '--console=plain'],
      { cwd, env, detached: true, stdio: ['ignore', 'pipe', 'pipe'] });
    let tail = '';
    let timedOut = false;
    const collect = (chunk) => {
      process.stdout.write(chunk);
      tail = (tail + chunk).slice(-8000);
    };
    child.stdout.on('data', collect);
    child.stderr.on('data', collect);
    const kill = () => { try { process.kill(-child.pid, 'SIGKILL'); } catch { /* already gone */ } };
    const timer = setTimeout(() => { timedOut = true; kill(); }, BUILD_TIMEOUT_MS);
    signal.addEventListener('abort', kill, { once: true });
    const done = () => { clearTimeout(timer); signal.removeEventListener('abort', kill); };
    child.on('error', () => { done(); reject(new BuildError('Gradle could not be started')); });
    child.on('close', (code) => {
      done();
      if (code === 0) return resolve();
      if (timedOut) return reject(new BuildError('Build timed out'));
      const reason = tail.split('* What went wrong:')[1]?.split('* Try:')[0].trim();
      const safe = reason?.replaceAll(cwd, '<project>').slice(0, 500);
      reject(new BuildError(safe ? `Gradle build failed: ${safe}` : 'Gradle build failed'));
    });
  });
}

/* ---------- GitHub Releases ---------- */

async function github(url, { method = 'GET', body, headers = {}, signal } = {}) {
  const timeout = AbortSignal.timeout(5 * 60 * 1000);
  const response = await fetch(url.startsWith('https:') ? url : `https://api.github.com/repos/${GH_REPOSITORY}${url}`, {
    method,
    body,
    signal: signal ? AbortSignal.any([signal, timeout]) : timeout,
    headers: {
      Authorization: `Bearer ${GH_TOKEN}`,
      Accept: 'application/vnd.github+json',
      'X-GitHub-Api-Version': '2022-11-28',
      'User-Agent': 'webview-build-worker',
      ...headers,
    },
  });
  if (!response.ok) throw new BuildError(`GitHub API error (HTTP ${response.status}) during ${method}`);
  return response.status === 204 ? null : response.json();
}

// Draft first, upload, then publish: also works when immutable releases are enabled.
async function publish(id, apkPath, fileName, signal) {
  const tag = `apk-${id}-${Date.now()}-${randomBytes(3).toString('hex')}`;
  const release = await github('/releases', {
    method: 'POST',
    signal,
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({
      tag_name: tag, name: `APK build ${id}`, body: 'Built by WebView APK Builder.',
      draft: true, ...(GITHUB_SHA && { target_commitish: GITHUB_SHA }),
    }),
  });
  try {
    progress(id, 'Uploading APK', 90);
    const uploadUrl = `${release.upload_url.replace(/\{.*\}$/, '')}?name=${encodeURIComponent(fileName)}`;
    await github(uploadUrl, {
      method: 'POST',
      signal,
      headers: { 'Content-Type': 'application/vnd.android.package-archive' },
      body: await readFile(apkPath),
    });
    await github(`/releases/${release.id}`, {
      method: 'PATCH',
      signal,
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ draft: false, make_latest: 'false' }),
    });
    // The download URL is only final after publishing.
    const published = await github(`/releases/${release.id}`, { signal });
    const asset = published.assets.find((a) => a.state === 'uploaded');
    if (!asset) throw new BuildError('Uploaded APK was not found on the release');
    return asset.browser_download_url;
  } catch (err) {
    await github(`/releases/${release.id}`, { method: 'DELETE' }).catch(() => log('Could not delete failed release'));
    throw err;
  }
}

/* ---------- Build pipeline ---------- */

async function build(request, id, signal) {
  let directory;
  try {
    progress(id, 'Validating request', 5);
    const { iconUrl, ...config } = validate(request);

    progress(id, 'Generating Android project', 15);
    directory = await mkdtemp(path.join(os.tmpdir(), 'webview-'));
    let icon = null;
    if (iconUrl) {
      progress(id, 'Downloading icon', 25);
      icon = await downloadIcon(iconUrl, signal);
    }
    for (const [name, content] of Object.entries(projectFiles(config, icon))) {
      const file = path.join(directory, name);
      await mkdir(path.dirname(file), { recursive: true });
      await writeFile(file, content);
    }

    progress(id, 'Building Android APK', 40);
    await runGradle(directory, signal);

    progress(id, 'Locating APK', 80);
    const apk = path.join(directory, 'app/build/outputs/apk/release/app-release.apk');
    await stat(apk).catch(() => { throw new BuildError('APK was not produced'); });

    progress(id, 'Creating GitHub release', 85);
    const slug = config.appName.normalize('NFKD').replace(/[^a-zA-Z0-9]+/g, '-').replace(/^-+|-+$/g, '');
    const fileName = `${slug || 'app'}.apk`;
    const downloadUrl = await publish(id, apk, fileName, signal);

    send({ type: 'build_complete', id, downloadUrl, fileName });
    log(`Build ${id} completed`);
  } catch (err) {
    const message = err instanceof BuildError ? err.message : 'Build failed';
    log(`Build ${id} failed: ${err instanceof BuildError ? message : err?.name}`);
    failed(id, message);
  } finally {
    if (directory) await rm(directory, { recursive: true, force: true }).catch(() => log('Cleanup failed'));
  }
}

/* ---------- Worker lifecycle ---------- */

function armIdleTimer() {
  clearTimeout(idleTimer);
  idleTimer = setTimeout(() => stop('idle_timeout'), IDLE_MS);
}

function stop(reason) {
  if (stopping) return;
  stopping = true;
  log(`Stopping: ${reason}`);
  clearTimeout(idleTimer);
  current?.controller.abort();
  send({ type: 'worker_stopping', reason });
  ws?.close(1000, reason);
  setTimeout(() => ws?.terminate(), 5000).unref();
}

async function onMessage(data) {
  let request;
  try { request = JSON.parse(data.toString()); } catch { return log('Ignored non-JSON message'); }
  if (request?.type === 'ping') return void send({ type: 'pong' });
  if (request?.type !== 'build') return;

  const { id } = request;
  if (typeof id !== 'string' || !/^[A-Za-z0-9_-]{1,64}$/.test(id)) {
    return void failed(null, 'Invalid build id (use 1-64 letters, digits, _ or -)');
  }
  if (stopping || draining) return void failed(id, 'Worker is stopping; start a new worker and retry');
  if (current) {
    if (current.id !== id) failed(id, 'Worker is busy; retry when the current build finishes');
    return;
  }

  // Claimed synchronously, so two builds can never start together.
  current = { id, controller: new AbortController() };
  clearTimeout(idleTimer);
  log(`Build ${id} accepted`);
  try {
    await build(request, id, current.controller.signal);
  } finally {
    current = null;
    if (draining) stop('max_runtime');
    else if (!stopping) armIdleTimer();
  }
}

function connect(attempt = 1) {
  let opened = false;
  let alive = true;
  let heartbeat;
  ws = new WebSocket(WS_URL, { handshakeTimeout: 30000, maxPayload: 64 * 1024 });

  ws.on('open', () => {
    opened = true;
    log('Connected');
    send({ type: 'register', role: 'build-worker', token: WS_TOKEN });
    send({ type: 'worker_ready', role: 'build-worker' });
    armIdleTimer();
    heartbeat = setInterval(() => {
      if (!alive) return ws.terminate();
      alive = false;
      ws.ping();
    }, 30000);
  });
  ws.on('pong', () => { alive = true; });
  ws.on('message', (data) => { onMessage(data).catch(() => log('Message handling failed')); });
  ws.on('error', () => log('WebSocket error'));
  ws.on('close', (code) => {
    clearInterval(heartbeat);
    log(`Connection closed (code ${code})`);
    if (!opened && !stopping && attempt < 5) return void setTimeout(() => connect(attempt + 1), attempt * 3000);
    stopping = true;
    clearTimeout(idleTimer);
    current?.controller.abort();
    if (!opened) process.exitCode = 1;
    // Give an aborted build time to clean up, then exit.
    const deadline = Date.now() + 10000;
    const wait = () => (current && Date.now() < deadline ? setTimeout(wait, 200) : process.exit());
    wait();
  });
}

if (!WS_URL?.startsWith('wss://') || !WS_TOKEN || !GH_TOKEN || !GH_REPOSITORY) {
  console.error('Missing or invalid WS_URL, WS_TOKEN, GH_TOKEN or GH_REPOSITORY');
  process.exit(1);
}

setTimeout(() => {
  draining = true;
  if (!current) stop('max_runtime');
}, MAX_LIFETIME_MS).unref();
process.on('SIGINT', () => stop('cancelled'));
process.on('SIGTERM', () => stop('cancelled'));
process.on('unhandledRejection', () => log('Unhandled rejection'));
connect();
