use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::os::raw::c_char;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

pub const OBOX_EXT_ABI_VERSION: u32 = 1;

pub type HostCallFn =
    unsafe extern "C" fn(method: *const c_char, params_json: *const c_char) -> *mut c_char;
pub type HostFreeFn = unsafe extern "C" fn(ptr: *mut c_char);

#[repr(C)]
#[derive(Copy, Clone)]
pub struct OboxHostVTable {
    pub abi_version: u32,
    pub host_call: HostCallFn,
    pub host_free: HostFreeFn,
}

// ============================================================================
// Enums (1:1 parity with @obox/api)
// ============================================================================

#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum StatusBarAlignment {
    Left = 1,
    Right = 2,
}

impl Default for StatusBarAlignment {
    fn default() -> Self {
        Self::Left
    }
}

#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ColorThemeKind {
    Light = 1,
    Dark = 2,
}

impl Default for ColorThemeKind {
    fn default() -> Self {
        Self::Dark
    }
}

#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProgressLocation {
    Window = 10,
    Notification = 15,
}

impl Default for ProgressLocation {
    fn default() -> Self {
        Self::Notification
    }
}

#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExtensionMode {
    Production = 1,
    Development = 2,
    Test = 3,
}

impl Default for ExtensionMode {
    fn default() -> Self {
        Self::Production
    }
}

#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ViewColumn {
    Active = -1,
    Beside = -2,
    One = 1,
    Two = 2,
}

impl Default for ViewColumn {
    fn default() -> Self {
        Self::Active
    }
}

#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ConfigurationTarget {
    Global = 1,
}

impl Default for ConfigurationTarget {
    fn default() -> Self {
        Self::Global
    }
}

#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum LogLevel {
    Off = 0,
    Trace = 1,
    Debug = 2,
    Info = 3,
    Warning = 4,
    Error = 5,
}

impl Default for LogLevel {
    fn default() -> Self {
        Self::Info
    }
}

// ============================================================================
// Core Primitives: Uri, ThemeIcon, Disposable, EventEmitter, CancellationToken
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct Uri {
    pub scheme: String,
    pub authority: String,
    pub path: String,
    pub query: String,
    pub fragment: String,
    pub fs_path: String,
}

impl Uri {
    pub fn file(path: &str) -> Self {
        let normalized = path.replace('\\', "/");
        let uri_path = if normalized.starts_with('/') {
            normalized.clone()
        } else {
            format!("/{normalized}")
        };
        Self {
            scheme: "file".to_string(),
            authority: String::new(),
            path: uri_path,
            query: String::new(),
            fragment: String::new(),
            fs_path: path.to_string(),
        }
    }

    pub fn parse(raw: &str) -> Self {
        if let Some(rest) = raw.strip_prefix("file://") {
            let fs_path = rest.to_string();
            return Self::file(&fs_path);
        }
        let (scheme, remainder) = match raw.find("://") {
            Some(idx) => (&raw[..idx], &raw[idx + 3..]),
            None => return Self::file(raw),
        };
        let (before_frag, fragment) = match remainder.find('#') {
            Some(idx) => (&remainder[..idx], remainder[idx + 1..].to_string()),
            None => (remainder, String::new()),
        };
        let (before_query, query) = match before_frag.find('?') {
            Some(idx) => (&before_frag[..idx], before_frag[idx + 1..].to_string()),
            None => (before_frag, String::new()),
        };
        let (authority, path) = match before_query.find('/') {
            Some(idx) => (before_query[..idx].to_string(), before_query[idx..].to_string()),
            None => (before_query.to_string(), String::new()),
        };
        let fs_path = path.clone();
        Self {
            scheme: scheme.to_string(),
            authority,
            path,
            query,
            fragment,
            fs_path,
        }
    }

    pub fn join_path(base: &Uri, segments: &[&str]) -> Self {
        let mut pb = PathBuf::from(&base.fs_path);
        for seg in segments {
            pb.push(seg);
        }
        let joined = pb.to_string_lossy().into_owned();
        if base.scheme == "file" {
            Self::file(&joined)
        } else {
            let mut next = base.clone();
            let mut p = base.path.trim_end_matches('/').to_string();
            for seg in segments {
                let s = seg.trim_start_matches('/');
                if !s.is_empty() {
                    p.push('/');
                    p.push_str(s);
                }
            }
            next.path = p.clone();
            next.fs_path = p;
            next
        }
    }

    pub fn with_parts(
        &self,
        scheme: Option<&str>,
        authority: Option<&str>,
        path: Option<&str>,
        query: Option<&str>,
        fragment: Option<&str>,
    ) -> Self {
        let next_path = path.map(String::from).unwrap_or_else(|| self.path.clone());
        let next_scheme = scheme.map(String::from).unwrap_or_else(|| self.scheme.clone());
        Self {
            scheme: next_scheme,
            authority: authority
                .map(String::from)
                .unwrap_or_else(|| self.authority.clone()),
            fs_path: next_path.clone(),
            path: next_path,
            query: query.map(String::from).unwrap_or_else(|| self.query.clone()),
            fragment: fragment
                .map(String::from)
                .unwrap_or_else(|| self.fragment.clone()),
        }
    }

    pub fn to_uri_string(&self) -> String {
        let mut out = if self.scheme.is_empty() {
            String::new()
        } else {
            format!("{}://{}", self.scheme, self.authority)
        };
        out.push_str(&self.path);
        if !self.query.is_empty() {
            out.push('?');
            out.push_str(&self.query);
        }
        if !self.fragment.is_empty() {
            out.push('#');
            out.push_str(&self.fragment);
        }
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThemeIcon {
    pub id: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub color: Option<String>,
}

impl ThemeIcon {
    pub fn new(id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            color: None,
        }
    }

    pub fn with_color(id: impl Into<String>, color: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            color: Some(color.into()),
        }
    }
}

#[derive(Clone, Default)]
pub struct Disposable {
    pub id: String,
    pub kind: String,
    disposed: Arc<AtomicBool>,
    on_dispose: Option<Arc<dyn Fn() + Send + Sync>>,
}

impl Disposable {
    pub fn new(kind: impl Into<String>, id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            kind: kind.into(),
            disposed: Arc::new(AtomicBool::new(false)),
            on_dispose: None,
        }
    }

    pub fn with_callback<F>(kind: impl Into<String>, id: impl Into<String>, f: F) -> Self
    where
        F: Fn() + Send + Sync + 'static,
    {
        Self {
            id: id.into(),
            kind: kind.into(),
            disposed: Arc::new(AtomicBool::new(false)),
            on_dispose: Some(Arc::new(f)),
        }
    }

    pub fn from_list(items: Vec<Disposable>) -> Self {
        let shared = Arc::new(Mutex::new(items));
        Self::with_callback("composite", "", move || {
            if let Ok(mut guard) = shared.lock() {
                for item in guard.drain(..) {
                    item.dispose();
                }
            }
        })
    }

    pub fn dispose(&self) {
        if !self.disposed.swap(true, Ordering::SeqCst) {
            if let Some(cb) = &self.on_dispose {
                cb();
            }
        }
    }

    pub fn is_disposed(&self) -> bool {
        self.disposed.load(Ordering::SeqCst)
    }
}

type EventListener<T> = Arc<dyn Fn(&T) + Send + Sync>;

pub struct EventEmitter<T: 'static> {
    next_id: Arc<AtomicU64>,
    listeners: Arc<Mutex<Vec<(u64, EventListener<T>)>>>,
}

impl<T: 'static> Clone for EventEmitter<T> {
    fn clone(&self) -> Self {
        Self {
            next_id: Arc::clone(&self.next_id),
            listeners: Arc::clone(&self.listeners),
        }
    }
}

impl<T: 'static> Default for EventEmitter<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: 'static> EventEmitter<T> {
    pub fn new() -> Self {
        Self {
            next_id: Arc::new(AtomicU64::new(1)),
            listeners: Arc::new(Mutex::new(Vec::new())),
        }
    }

    pub fn subscribe<F>(&self, listener: F) -> Disposable
    where
        F: Fn(&T) + Send + Sync + 'static,
    {
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        if let Ok(mut guard) = self.listeners.lock() {
            guard.push((id, Arc::new(listener)));
        }
        let listeners = Arc::clone(&self.listeners);
        Disposable::with_callback("eventListener", id.to_string(), move || {
            if let Ok(mut guard) = listeners.lock() {
                guard.retain(|(entry_id, _)| *entry_id != id);
            }
        })
    }

    pub fn event<F>(&self, listener: F) -> Disposable
    where
        F: Fn(&T) + Send + Sync + 'static,
    {
        self.subscribe(listener)
    }

    pub fn fire(&self, data: &T) {
        let snapshot: Vec<EventListener<T>> = match self.listeners.lock() {
            Ok(guard) => guard.iter().map(|(_, cb)| Arc::clone(cb)).collect(),
            Err(_) => Vec::new(),
        };
        for cb in snapshot {
            cb(data);
        }
    }

    pub fn dispose(&self) {
        if let Ok(mut guard) = self.listeners.lock() {
            guard.clear();
        }
    }
}

#[derive(Clone)]
pub struct CancellationToken {
    cancelled: Arc<AtomicBool>,
    emitter: EventEmitter<()>,
}

impl CancellationToken {
    pub fn none() -> Self {
        Self {
            cancelled: Arc::new(AtomicBool::new(false)),
            emitter: EventEmitter::new(),
        }
    }

    pub fn is_cancellation_requested(&self) -> bool {
        self.cancelled.load(Ordering::SeqCst)
    }

    pub fn on_cancellation_requested<F>(&self, listener: F) -> Disposable
    where
        F: Fn() + Send + Sync + 'static,
    {
        if self.is_cancellation_requested() {
            listener();
            return Disposable::default();
        }
        self.emitter.subscribe(move |_| listener())
    }
}

#[derive(Clone)]
pub struct CancellationTokenSource {
    pub token: CancellationToken,
}

impl Default for CancellationTokenSource {
    fn default() -> Self {
        Self::new()
    }
}

impl CancellationTokenSource {
    pub fn new() -> Self {
        Self {
            token: CancellationToken::none(),
        }
    }

    pub fn cancel(&self) {
        if !self.token.cancelled.swap(true, Ordering::SeqCst) {
            self.token.emitter.fire(&());
        }
    }

    pub fn dispose(&self) {
        self.token.emitter.dispose();
    }
}

// ============================================================================
// Context Snapshot & Host RPC Plumbing
// ============================================================================

#[derive(Debug, Clone, Deserialize, Serialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct ContextSnapshot {
    #[serde(default)]
    pub extension_id: String,
    #[serde(default)]
    pub extension_name: String,
    #[serde(default)]
    pub author: String,
    #[serde(default)]
    pub is_system: bool,
    #[serde(default)]
    pub extension_path: String,
    #[serde(default)]
    pub global_storage_path: String,
    #[serde(default)]
    pub log_path: String,
    #[serde(default)]
    pub locale: String,
    #[serde(default)]
    pub platform: String,
    #[serde(default)]
    pub arch: String,
    #[serde(default)]
    pub global_state: HashMap<String, Value>,
    #[serde(default)]
    pub secrets: HashMap<String, String>,
    #[serde(default)]
    pub settings: HashMap<String, Value>,
    #[serde(default)]
    pub l10n_bundle: HashMap<String, String>,
    // Extended snapshot fields (serde(default) for 100% backward compatibility)
    #[serde(default)]
    pub extensions_path: String,
    #[serde(default)]
    pub user_extensions_path: String,
    #[serde(default)]
    pub machine_id: String,
    #[serde(default)]
    pub session_id: String,
    #[serde(default)]
    pub extension_mode: i32,
    #[serde(default)]
    pub active_theme: Value,
    #[serde(default)]
    pub themes: Vec<Value>,
    #[serde(default)]
    pub apps: Vec<Value>,
    #[serde(default)]
    pub extensions: Vec<Value>,
    #[serde(default)]
    pub commands: Vec<String>,
    #[serde(default)]
    pub search_providers: Vec<Value>,
    #[serde(default)]
    pub window_state: Value,
    #[serde(default)]
    pub default_settings: HashMap<String, Value>,
    #[serde(default)]
    pub open_windows: Vec<Value>,
    #[serde(default)]
    pub package_json: Value,
}

type CommandHandler = Arc<dyn Fn(&[Value]) -> Result<Value, String> + Send + Sync>;

static HOST_VTABLE: OnceLock<Mutex<Option<OboxHostVTable>>> = OnceLock::new();
static COMMAND_HANDLERS: OnceLock<Mutex<HashMap<String, CommandHandler>>> = OnceLock::new();
static NEXT_HANDLE_SEQ: AtomicU64 = AtomicU64::new(1);

fn vtable_slot() -> &'static Mutex<Option<OboxHostVTable>> {
    HOST_VTABLE.get_or_init(|| Mutex::new(None))
}

fn command_registry() -> &'static Mutex<HashMap<String, CommandHandler>> {
    COMMAND_HANDLERS.get_or_init(|| Mutex::new(HashMap::new()))
}

fn next_handle_id(prefix: &str) -> String {
    let id = NEXT_HANDLE_SEQ.fetch_add(1, Ordering::Relaxed);
    format!("{prefix}-{id}")
}

#[doc(hidden)]
pub fn set_host_vtable(vtable: Option<OboxHostVTable>) {
    if let Ok(mut guard) = vtable_slot().lock() {
        *guard = vtable;
    }
}

#[doc(hidden)]
pub fn clear_command_handlers() {
    if let Ok(mut guard) = command_registry().lock() {
        guard.clear();
    }
}

#[doc(hidden)]
pub fn invoke_registered_command(command: &str, args: &[Value]) -> Result<Value, String> {
    let handler = {
        let guard = command_registry()
            .lock()
            .map_err(|_| "Command registry lock poisoned".to_string())?;
        guard
            .get(command)
            .cloned()
            .ok_or_else(|| format!("Command \"{command}\" is not registered by this Rust extension"))?
    };
    handler(args)
}

pub fn host_rpc(method: &str, params: Value) -> Result<Value, String> {
    let vtable = vtable_slot()
        .lock()
        .ok()
        .and_then(|g| *g)
        .ok_or_else(|| "obox host vtable is not initialized".to_string())?;

    let c_method = CString::new(method).map_err(|e| e.to_string())?;
    let c_params = CString::new(params.to_string()).map_err(|e| e.to_string())?;

    let raw_ptr = unsafe { (vtable.host_call)(c_method.as_ptr(), c_params.as_ptr()) };
    if raw_ptr.is_null() {
        return Ok(Value::Null);
    }
    let response_str = unsafe { CStr::from_ptr(raw_ptr).to_string_lossy().into_owned() };
    unsafe { (vtable.host_free)(raw_ptr) };

    serde_json::from_str(&response_str).map_err(|e| e.to_string())
}

// ============================================================================
// ExtensionContext & Context Sub-APIs
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct ExtensionInfo {
    pub id: String,
    pub extension_name: String,
    pub author: String,
    pub is_system: bool,
    pub extension_path: String,
    pub extension_uri: Uri,
    pub is_active: bool,
    pub package_json: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exports: Option<Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecretStorageChangeEvent {
    pub key: String,
}

#[derive(Clone)]
pub struct GlobalMemento {
    extension_id: String,
    sync_keys: Arc<Mutex<Vec<String>>>,
}

impl GlobalMemento {
    pub fn keys(&self) -> Vec<String> {
        host_rpc("context.globalState.keys", json!({ "extensionId": self.extension_id }))
            .ok()
            .and_then(|v| serde_json::from_value(v.get("keys").cloned().unwrap_or(Value::Null)).ok())
            .unwrap_or_default()
    }

    pub fn get(&self, key: &str) -> Option<Value> {
        host_rpc(
            "context.globalState.get",
            json!({ "extensionId": self.extension_id, "key": key }),
        )
        .ok()
        .and_then(|v| v.get("value").cloned())
        .filter(|v| !v.is_null())
    }

    pub fn get_or(&self, key: &str, default_value: Value) -> Value {
        self.get(key).unwrap_or(default_value)
    }

    pub fn update(&self, key: &str, value: Value) -> Result<(), String> {
        host_rpc(
            "context.globalState.update",
            json!({ "extensionId": self.extension_id, "key": key, "value": value }),
        )?;
        Ok(())
    }

    pub fn set_keys_for_sync(&self, keys: &[&str]) {
        if let Ok(mut guard) = self.sync_keys.lock() {
            *guard = keys.iter().map(|k| (*k).to_string()).collect();
        }
        let _ = host_rpc(
            "context.globalState.setKeysForSync",
            json!({ "extensionId": self.extension_id, "keys": keys }),
        );
    }
}

#[derive(Clone)]
pub struct SecretStorage {
    extension_id: String,
    pub on_did_change: EventEmitter<SecretStorageChangeEvent>,
}

impl SecretStorage {
    pub fn get(&self, key: &str) -> Option<String> {
        host_rpc(
            "context.secrets.get",
            json!({ "extensionId": self.extension_id, "key": key }),
        )
        .ok()
        .and_then(|v| v.get("value").and_then(Value::as_str).map(String::from))
    }

    pub fn store(&self, key: &str, value: &str) -> Result<(), String> {
        host_rpc(
            "context.secrets.store",
            json!({ "extensionId": self.extension_id, "key": key, "value": value }),
        )?;
        self.on_did_change.fire(&SecretStorageChangeEvent {
            key: key.to_string(),
        });
        Ok(())
    }

    pub fn delete(&self, key: &str) -> Result<(), String> {
        host_rpc(
            "context.secrets.delete",
            json!({ "extensionId": self.extension_id, "key": key }),
        )?;
        self.on_did_change.fire(&SecretStorageChangeEvent {
            key: key.to_string(),
        });
        Ok(())
    }
}

#[derive(Clone)]
pub struct ExtensionLogger {
    extension_id: String,
    pub log_level: LogLevel,
}

impl ExtensionLogger {
    fn emit(&self, level: &str, message: &str) {
        let _ = host_rpc(
            "context.logger.log",
            json!({ "extensionId": self.extension_id, "level": level, "message": message }),
        );
    }

    pub fn trace(&self, message: &str) {
        self.emit("trace", message);
    }
    pub fn debug(&self, message: &str) {
        self.emit("debug", message);
    }
    pub fn info(&self, message: &str) {
        self.emit("info", message);
    }
    pub fn warn(&self, message: &str) {
        self.emit("warn", message);
    }
    pub fn error(&self, message: &str) {
        self.emit("error", message);
    }
}

#[derive(Clone, Default)]
pub struct OboxL10n {
    pub locale: String,
    pub bundle: HashMap<String, String>,
}

impl OboxL10n {
    pub fn t(&self, key: &str) -> String {
        self.bundle
            .get(key)
            .cloned()
            .unwrap_or_else(|| key.to_string())
    }

    pub fn t_with_args(&self, message: &str, args: &[&str]) -> String {
        let mut out = self.t(message);
        for (idx, val) in args.iter().enumerate() {
            out = out.replace(&format!("{{{idx}}}"), val);
        }
        out
    }

    pub fn t_named(&self, message: &str, args: &HashMap<String, String>) -> String {
        let mut out = self.t(message);
        for (k, v) in args {
            out = out.replace(&format!("{{{k}}}"), v);
        }
        out
    }
}

fn extension_mode_from_i32(raw: i32) -> ExtensionMode {
    match raw {
        2 => ExtensionMode::Development,
        3 => ExtensionMode::Test,
        _ => ExtensionMode::Production,
    }
}

/// VS Code / obox TypeScript-aligned `ExtensionContext` for Rust extensions.
pub struct ExtensionContext {
    pub extension_id: String,
    pub extension_name: String,
    pub author: String,
    pub is_system: bool,
    pub extension_path: String,
    pub extension_uri: Uri,
    pub extension_mode: ExtensionMode,
    pub extension: ExtensionInfo,
    pub global_storage_path: String,
    pub global_storage_uri: Uri,
    pub log_path: String,
    pub log_uri: Uri,
    pub subscriptions: Vec<Disposable>,
    pub global_state: GlobalMemento,
    pub secrets: SecretStorage,
    pub l10n: OboxL10n,
    pub logger: ExtensionLogger,
}

impl ExtensionContext {
    pub fn from_snapshot(snap: ContextSnapshot) -> Self {
        let ext_id = snap.extension_id.clone();
        let ext_uri = Uri::file(&snap.extension_path);
        let storage_uri = Uri::file(&snap.global_storage_path);
        let log_uri = Uri::file(&snap.log_path);
        let ext_info = ExtensionInfo {
            id: ext_id.clone(),
            extension_name: snap.extension_name.clone(),
            author: snap.author.clone(),
            is_system: snap.is_system,
            extension_path: snap.extension_path.clone(),
            extension_uri: ext_uri.clone(),
            is_active: true,
            package_json: snap.package_json.clone(),
            exports: None,
        };

        Self {
            extension_id: ext_id.clone(),
            extension_name: snap.extension_name,
            author: snap.author,
            is_system: snap.is_system,
            extension_path: snap.extension_path,
            extension_uri: ext_uri,
            extension_mode: extension_mode_from_i32(snap.extension_mode),
            extension: ext_info,
            global_storage_path: snap.global_storage_path,
            global_storage_uri: storage_uri,
            log_path: snap.log_path,
            log_uri,
            subscriptions: Vec::new(),
            global_state: GlobalMemento {
                extension_id: ext_id.clone(),
                sync_keys: Arc::new(Mutex::new(Vec::new())),
            },
            secrets: SecretStorage {
                extension_id: ext_id.clone(),
                on_did_change: EventEmitter::new(),
            },
            l10n: OboxL10n {
                locale: snap.locale,
                bundle: snap.l10n_bundle,
            },
            logger: ExtensionLogger {
                extension_id: ext_id,
                log_level: LogLevel::Info,
            },
        }
    }

    pub fn as_absolute_path(&self, relative_path: &str) -> String {
        PathBuf::from(&self.extension_path)
            .join(relative_path)
            .to_string_lossy()
            .into_owned()
    }
}

// ============================================================================
// 1. Commands Namespace (`obox.commands`)
// ============================================================================

#[derive(Clone, Default)]
pub struct CommandsApi;

impl CommandsApi {
    pub fn register_command<F>(&self, command: &str, handler: F) -> Disposable
    where
        F: Fn(&[Value]) -> Result<Value, String> + Send + Sync + 'static,
    {
        if let Ok(mut guard) = command_registry().lock() {
            guard.insert(command.to_string(), Arc::new(handler));
        }
        let _ = host_rpc("commands.registerCommand", json!({ "command": command }));
        let cmd_owned = command.to_string();
        Disposable::with_callback("command", command, move || {
            if let Ok(mut guard) = command_registry().lock() {
                guard.remove(&cmd_owned);
            }
            let _ = host_rpc("commands.unregisterCommand", json!({ "command": cmd_owned }));
        })
    }

    pub fn execute_command(&self, command: &str, args: Vec<Value>) -> Result<Value, String> {
        host_rpc(
            "commands.executeCommand",
            json!({ "command": command, "args": args }),
        )
    }

    pub fn get_commands(&self, filter_internal: bool) -> Vec<String> {
        host_rpc(
            "commands.getCommands",
            json!({ "filterInternal": filter_internal }),
        )
        .ok()
        .and_then(|v| serde_json::from_value(v.get("commands").cloned().unwrap_or(Value::Null)).ok())
        .unwrap_or_default()
    }
}

// ============================================================================
// 2. Window Namespace (`obox.window`)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct ColorTheme {
    pub id: String,
    pub kind: ColorThemeKind,
    #[serde(default)]
    pub tokens: Value,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct WindowState {
    pub focused: bool,
    pub maximized: bool,
    pub pinned: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct QuickPickItem {
    pub label: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub description: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub icon: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub picked: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct QuickPickOptions {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub place_holder: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ignore_focus_out: Option<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct InputBoxOptions {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub prompt: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub place_holder: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub password: Option<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct ProgressOptions {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub location: Option<ProgressLocation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cancellable: Option<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct ProgressUpdate {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub increment: Option<f64>,
}

#[derive(Clone)]
pub struct ProgressReporter {
    id: String,
    title: String,
}

impl ProgressReporter {
    pub fn report(&self, update: ProgressUpdate) {
        let _ = host_rpc(
            "window.progress.report",
            json!({
                "id": self.id,
                "title": self.title,
                "message": update.message,
                "increment": update.increment
            }),
        );
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct FileDialogFilter {
    pub name: String,
    pub extensions: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct OpenDialogOptions {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub default_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub can_select_files: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub can_select_folders: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub can_select_many: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub filters: Option<Vec<FileDialogFilter>>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct SaveDialogOptions {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub default_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub filters: Option<Vec<FileDialogFilter>>,
}

#[derive(Clone)]
pub struct StatusBarItem {
    pub id: String,
    pub alignment: StatusBarAlignment,
    pub priority: i32,
    pub text: String,
    pub tooltip: Option<String>,
    pub icon: Option<String>,
    pub command: Option<String>,
    pub command_args: Option<Vec<Value>>,
    visible: bool,
}

impl StatusBarItem {
    pub fn show(&mut self) {
        self.visible = true;
        let _ = host_rpc(
            "window.upsertStatusBarItem",
            json!({
                "id": self.id,
                "alignment": if self.alignment == StatusBarAlignment::Right { "right" } else { "left" },
                "priority": self.priority,
                "text": self.text,
                "tooltip": self.tooltip,
                "icon": self.icon,
                "command": self.command,
                "commandArgs": self.command_args,
                "visible": true
            }),
        );
    }

    pub fn hide(&mut self) {
        self.visible = false;
        let _ = host_rpc("window.hideStatusBarItem", json!({ "id": self.id }));
    }

    pub fn dispose(&mut self) {
        self.visible = false;
        let _ = host_rpc("window.disposeStatusBarItem", json!({ "id": self.id }));
    }

    pub fn into_disposable(&self) -> Disposable {
        let id = self.id.clone();
        Disposable::with_callback("statusBarItem", id.clone(), move || {
            let _ = host_rpc("window.disposeStatusBarItem", json!({ "id": id }));
        })
    }
}

#[derive(Clone)]
pub struct OutputChannel {
    pub name: String,
    lines: Arc<Mutex<Vec<String>>>,
}

impl OutputChannel {
    pub fn lines(&self) -> Vec<String> {
        self.lines.lock().map(|g| g.clone()).unwrap_or_default()
    }

    pub fn append(&self, value: &str) {
        if let Ok(mut guard) = self.lines.lock() {
            if let Some(last) = guard.last_mut() {
                last.push_str(value);
            } else {
                guard.push(value.to_string());
            }
        }
        let _ = host_rpc(
            "window.outputChannel.append",
            json!({ "name": self.name, "value": value }),
        );
    }

    pub fn append_line(&self, value: &str) {
        if let Ok(mut guard) = self.lines.lock() {
            guard.push(value.to_string());
        }
        let _ = host_rpc(
            "window.outputChannel.appendLine",
            json!({ "name": self.name, "value": value }),
        );
    }

    pub fn clear(&self) {
        if let Ok(mut guard) = self.lines.lock() {
            guard.clear();
        }
        let _ = host_rpc("window.outputChannel.clear", json!({ "name": self.name }));
    }

    pub fn show(&self, preserve_focus: bool) {
        let _ = host_rpc(
            "window.outputChannel.show",
            json!({ "name": self.name, "preserveFocus": preserve_focus }),
        );
    }

    pub fn hide(&self) {
        let _ = host_rpc("window.outputChannel.hide", json!({ "name": self.name }));
    }

    pub fn dispose(&self) {
        self.clear();
        let _ = host_rpc("window.outputChannel.dispose", json!({ "name": self.name }));
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct WebviewPanelOptions {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub width: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub height: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mode: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub icon: Option<String>,
}

#[derive(Clone)]
pub struct WebviewPanel {
    pub id: String,
    pub view_type: String,
    pub title: String,
    pub html: String,
    pub on_did_dispose: EventEmitter<()>,
}

impl WebviewPanel {
    pub fn set_html(&mut self, html: impl Into<String>) {
        self.html = html.into();
        let _ = host_rpc(
            "window.webview.setHtml",
            json!({ "id": self.id, "html": self.html }),
        );
    }

    pub fn set_title(&mut self, title: impl Into<String>) {
        self.title = title.into();
        let _ = host_rpc(
            "window.updateWindow",
            json!({ "id": self.id, "title": self.title }),
        );
    }

    pub fn post_message(&self, message: Value) -> Result<bool, String> {
        let resp = host_rpc(
            "window.postMessage",
            json!({ "id": self.id, "message": message }),
        )?;
        Ok(resp.get("ok").and_then(Value::as_bool).unwrap_or(true))
    }

    pub fn reveal(&self) {
        let _ = host_rpc("window.focusWindow", json!({ "id": self.id }));
    }

    pub fn dispose(&self) {
        let _ = host_rpc("window.closeWindow", json!({ "windowId": self.id }));
        self.on_did_dispose.fire(&());
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct OpenNewWindowOptions {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,
    pub title: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub icon: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub width: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub height: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub min_width: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub min_height: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub x: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub y: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub resizable: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub always_on_top: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub modal: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub frame: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub app_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub url: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub html: Option<String>,
}

#[derive(Clone)]
pub struct OboxWindowHandle {
    pub id: String,
    pub title: String,
    pub target: String,
    pub on_did_close: EventEmitter<()>,
}

impl OboxWindowHandle {
    pub fn close(&self) -> Result<(), String> {
        host_rpc("window.closeWindow", json!({ "windowId": self.id }))?;
        self.on_did_close.fire(&());
        Ok(())
    }

    pub fn focus(&self) -> Result<(), String> {
        host_rpc("window.focusWindow", json!({ "id": self.id }))?;
        Ok(())
    }

    pub fn minimize(&self) -> Result<(), String> {
        host_rpc(
            "window.updateWindow",
            json!({ "id": self.id, "action": "minimize" }),
        )?;
        Ok(())
    }

    pub fn maximize(&self) -> Result<(), String> {
        host_rpc(
            "window.updateWindow",
            json!({ "id": self.id, "action": "maximize" }),
        )?;
        Ok(())
    }

    pub fn set_title(&self, title: &str) -> Result<(), String> {
        host_rpc(
            "window.updateWindow",
            json!({ "id": self.id, "title": title }),
        )?;
        Ok(())
    }

    pub fn set_always_on_top(&self, flag: bool) -> Result<(), String> {
        host_rpc(
            "window.updateWindow",
            json!({ "id": self.id, "alwaysOnTop": flag }),
        )?;
        Ok(())
    }

    pub fn post_message(&self, message: Value) -> Result<bool, String> {
        let resp = host_rpc(
            "window.postMessage",
            json!({ "id": self.id, "message": message }),
        )?;
        Ok(resp.get("ok").and_then(Value::as_bool).unwrap_or(true))
    }
}

#[derive(Clone)]
pub struct WindowApi {
    pub active_color_theme: ColorTheme,
    pub state: WindowState,
    pub on_did_open_window: EventEmitter<OboxWindowHandle>,
    pub on_did_close_window: EventEmitter<String>,
    pub on_did_change_active_color_theme: EventEmitter<ColorTheme>,
    pub on_did_change_window_state: EventEmitter<WindowState>,
}

impl Default for WindowApi {
    fn default() -> Self {
        Self {
            active_color_theme: ColorTheme::default(),
            state: WindowState::default(),
            on_did_open_window: EventEmitter::new(),
            on_did_close_window: EventEmitter::new(),
            on_did_change_active_color_theme: EventEmitter::new(),
            on_did_change_window_state: EventEmitter::new(),
        }
    }
}

impl WindowApi {
    pub fn show_information_message(&self, message: &str) {
        let _ = host_rpc("window.showInformationMessage", json!({ "message": message }));
    }

    pub fn show_information_message_with_items(
        &self,
        message: &str,
        items: &[&str],
    ) -> Option<String> {
        host_rpc(
            "window.showInformationMessage",
            json!({ "message": message, "items": items }),
        )
        .ok()
        .and_then(|v| v.get("picked").and_then(Value::as_str).map(String::from))
    }

    pub fn show_warning_message(&self, message: &str) {
        let _ = host_rpc("window.showWarningMessage", json!({ "message": message }));
    }

    pub fn show_warning_message_with_items(
        &self,
        message: &str,
        items: &[&str],
    ) -> Option<String> {
        host_rpc(
            "window.showWarningMessage",
            json!({ "message": message, "items": items }),
        )
        .ok()
        .and_then(|v| v.get("picked").and_then(Value::as_str).map(String::from))
    }

    pub fn show_error_message(&self, message: &str) {
        let _ = host_rpc("window.showErrorMessage", json!({ "message": message }));
    }

    pub fn show_error_message_with_items(
        &self,
        message: &str,
        items: &[&str],
    ) -> Option<String> {
        host_rpc(
            "window.showErrorMessage",
            json!({ "message": message, "items": items }),
        )
        .ok()
        .and_then(|v| v.get("picked").and_then(Value::as_str).map(String::from))
    }

    /// Backward-compatible status bar upsert helper.
    pub fn set_status_bar_message(&self, id: &str, text: &str, tooltip: Option<&str>) {
        let _ = host_rpc(
            "window.upsertStatusBarItem",
            json!({ "id": id, "text": text, "tooltip": tooltip }),
        );
    }

    /// `@obox/api`-aligned temporary status bar message returning a `Disposable`.
    pub fn set_status_bar_text(&self, text: &str, hide_after_ms: Option<u64>) -> Disposable {
        let id = next_handle_id("sb-msg");
        let _ = host_rpc(
            "window.setStatusBarMessage",
            json!({ "id": id, "text": text, "hideAfterTimeout": hide_after_ms }),
        );
        let id_clone = id.clone();
        Disposable::with_callback("statusBarMessage", id, move || {
            let _ = host_rpc("window.disposeStatusBarItem", json!({ "id": id_clone }));
        })
    }

    pub fn show_quick_pick(
        &self,
        items: &[QuickPickItem],
        options: Option<&QuickPickOptions>,
    ) -> Option<Value> {
        host_rpc(
            "window.showQuickPick",
            json!({ "items": items, "options": options }),
        )
        .ok()
        .and_then(|v| v.get("picked").cloned())
        .filter(|v| !v.is_null())
    }

    pub fn show_input_box(&self, options: Option<&InputBoxOptions>) -> Option<String> {
        host_rpc("window.showInputBox", json!({ "options": options }))
            .ok()
            .and_then(|v| v.get("value").and_then(Value::as_str).map(String::from))
    }

    pub fn with_progress<R, F>(
        &self,
        options: &ProgressOptions,
        task: F,
    ) -> Result<R, String>
    where
        F: FnOnce(&ProgressReporter, &CancellationToken) -> Result<R, String>,
    {
        let id = next_handle_id("progress");
        let title = options.title.clone().unwrap_or_default();
        let _ = host_rpc(
            "window.progress.start",
            json!({
                "id": id,
                "title": title,
                "location": options.location.unwrap_or_default() as i32,
                "cancellable": options.cancellable.unwrap_or(false)
            }),
        );
        let reporter = ProgressReporter {
            id: id.clone(),
            title,
        };
        let cts = CancellationTokenSource::new();
        let res = task(&reporter, &cts.token);
        let _ = host_rpc("window.progress.end", json!({ "id": id }));
        cts.dispose();
        res
    }

    pub fn show_open_dialog(&self, options: Option<&OpenDialogOptions>) -> Option<Vec<String>> {
        host_rpc("window.showOpenDialog", json!({ "options": options }))
            .ok()
            .and_then(|v| {
                serde_json::from_value(v.get("filePaths").cloned().unwrap_or(Value::Null)).ok()
            })
    }

    pub fn show_save_dialog(&self, options: Option<&SaveDialogOptions>) -> Option<String> {
        host_rpc("window.showSaveDialog", json!({ "options": options }))
            .ok()
            .and_then(|v| v.get("filePath").and_then(Value::as_str).map(String::from))
    }

    pub fn create_status_bar_item(
        &self,
        alignment: Option<StatusBarAlignment>,
        priority: Option<i32>,
    ) -> StatusBarItem {
        StatusBarItem {
            id: next_handle_id("sb-item"),
            alignment: alignment.unwrap_or(StatusBarAlignment::Left),
            priority: priority.unwrap_or(0),
            text: String::new(),
            tooltip: None,
            icon: None,
            command: None,
            command_args: None,
            visible: false,
        }
    }

    pub fn create_output_channel(&self, name: &str) -> OutputChannel {
        let _ = host_rpc("window.createOutputChannel", json!({ "name": name }));
        OutputChannel {
            name: name.to_string(),
            lines: Arc::new(Mutex::new(Vec::new())),
        }
    }

    pub fn create_webview_panel(
        &self,
        view_type: &str,
        title: &str,
        options: Option<&WebviewPanelOptions>,
    ) -> WebviewPanel {
        let id = next_handle_id("webview");
        let _ = host_rpc(
            "window.createWebviewPanel",
            json!({
                "id": id,
                "viewType": view_type,
                "title": title,
                "options": options
            }),
        );
        WebviewPanel {
            id,
            view_type: view_type.to_string(),
            title: title.to_string(),
            html: String::new(),
            on_did_dispose: EventEmitter::new(),
        }
    }

    pub fn open_window(&self, options: &OpenNewWindowOptions) -> Result<OboxWindowHandle, String> {
        let id = options
            .id
            .clone()
            .unwrap_or_else(|| next_handle_id("obox-win"));
        let target = options
            .target
            .clone()
            .unwrap_or_else(|| "floating".to_string());
        let mut payload = serde_json::to_value(options).unwrap_or_else(|_| json!({}));
        if let Some(obj) = payload.as_object_mut() {
            obj.insert("id".to_string(), Value::String(id.clone()));
        }
        host_rpc("window.openWindow", payload)?;
        let handle = OboxWindowHandle {
            id,
            title: options.title.clone(),
            target,
            on_did_close: EventEmitter::new(),
        };
        self.on_did_open_window.fire(&handle);
        Ok(handle)
    }

    pub fn create_window(&self, options: &OpenNewWindowOptions) -> Result<OboxWindowHandle, String> {
        self.open_window(options)
    }

    pub fn get_open_windows(&self) -> Vec<OboxWindowHandle> {
        let resp = host_rpc("window.getOpenWindows", json!({})).unwrap_or(Value::Null);
        resp.get("windows")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .map(|w| OboxWindowHandle {
                        id: w
                            .get("id")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        title: w
                            .get("title")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string(),
                        target: w
                            .get("target")
                            .and_then(Value::as_str)
                            .unwrap_or("floating")
                            .to_string(),
                        on_did_close: EventEmitter::new(),
                    })
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn close_window(&self, window_id: &str) -> Result<(), String> {
        host_rpc("window.closeWindow", json!({ "windowId": window_id }))?;
        self.on_did_close_window.fire(&window_id.to_string());
        Ok(())
    }
}

// ============================================================================
// 3. Workspace Namespace (`obox.workspace`)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ConfigurationInspection {
    pub key: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub default_value: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub global_value: Option<Value>,
}

#[derive(Debug, Clone)]
pub struct ConfigurationChangeEvent {
    changed_keys: Vec<String>,
}

impl ConfigurationChangeEvent {
    pub fn new(changed_keys: Vec<String>) -> Self {
        Self { changed_keys }
    }

    pub fn affects_configuration(&self, section: &str) -> bool {
        if self.changed_keys.is_empty() {
            return true;
        }
        self.changed_keys
            .iter()
            .any(|k| k == section || k.starts_with(&format!("{section}.")))
    }
}

#[derive(Clone)]
pub struct WorkspaceConfiguration {
    section: Option<String>,
    settings: HashMap<String, Value>,
    defaults: HashMap<String, Value>,
}

impl WorkspaceConfiguration {
    fn full_key(&self, key: &str) -> String {
        match &self.section {
            Some(prefix) if !prefix.is_empty() => format!("{prefix}.{key}"),
            _ => key.to_string(),
        }
    }

    pub fn get(&self, key: &str) -> Option<Value> {
        let full = self.full_key(key);
        if let Ok(resp) = host_rpc("workspace.getConfiguration", json!({ "key": full })) {
            if let Some(val) = resp.get("value") {
                if !val.is_null() {
                    return Some(val.clone());
                }
            }
        }
        self.settings.get(&full).cloned()
    }

    pub fn get_or(&self, key: &str, default_value: Value) -> Value {
        self.get(key).unwrap_or(default_value)
    }

    pub fn has(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub fn inspect(&self, key: &str) -> ConfigurationInspection {
        let full = self.full_key(key);
        ConfigurationInspection {
            key: full.clone(),
            default_value: self.defaults.get(&full).cloned(),
            global_value: self.get(key),
        }
    }

    pub fn update(&self, key: &str, value: Value) -> Result<(), String> {
        let full = self.full_key(key);
        host_rpc(
            "workspace.updateConfiguration",
            json!({ "key": full, "value": value }),
        )?;
        Ok(())
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FileStat {
    pub is_file: bool,
    pub is_directory: bool,
    pub size: u64,
    pub ctime: f64,
    pub mtime: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DirEntry {
    pub name: String,
    #[serde(rename = "type")]
    pub entry_type: String,
}

#[derive(Clone, Default)]
pub struct WorkspaceFileSystem;

impl WorkspaceFileSystem {
    pub fn read_file(&self, file_path: &str) -> Result<String, String> {
        let resp = host_rpc("workspace.fs.readFile", json!({ "path": file_path }))?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("readFile failed")
                .to_string());
        }
        Ok(resp
            .get("content")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string())
    }

    pub fn write_file(&self, file_path: &str, content: &str) -> Result<(), String> {
        let resp = host_rpc(
            "workspace.fs.writeFile",
            json!({ "path": file_path, "content": content }),
        )?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("writeFile failed")
                .to_string());
        }
        Ok(())
    }

    pub fn stat(&self, file_path: &str) -> Result<FileStat, String> {
        let resp = host_rpc("workspace.fs.stat", json!({ "path": file_path }))?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("stat failed")
                .to_string());
        }
        let stat_val = resp.get("stat").cloned().unwrap_or(resp);
        serde_json::from_value(stat_val).map_err(|e| format!("Invalid stat response: {e}"))
    }

    pub fn read_directory(&self, dir_path: &str) -> Result<Vec<DirEntry>, String> {
        let resp = host_rpc("workspace.fs.readDirectory", json!({ "path": dir_path }))?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("readDirectory failed")
                .to_string());
        }
        let entries_val = resp.get("entries").cloned().unwrap_or_else(|| json!([]));
        serde_json::from_value(entries_val).map_err(|e| format!("Invalid readDirectory response: {e}"))
    }

    pub fn create_directory(&self, dir_path: &str) -> Result<(), String> {
        let resp = host_rpc("workspace.fs.createDirectory", json!({ "path": dir_path }))?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("createDirectory failed")
                .to_string());
        }
        Ok(())
    }

    pub fn delete(&self, target_path: &str, recursive: bool) -> Result<(), String> {
        let resp = host_rpc(
            "workspace.fs.delete",
            json!({ "path": target_path, "recursive": recursive }),
        )?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("delete failed")
                .to_string());
        }
        Ok(())
    }
}

#[derive(Clone)]
pub struct WorkspaceApi {
    settings: HashMap<String, Value>,
    defaults: HashMap<String, Value>,
    pub fs: WorkspaceFileSystem,
    pub extensions_path: String,
    pub user_extensions_path: String,
    pub on_did_change_configuration: EventEmitter<ConfigurationChangeEvent>,
}

impl WorkspaceApi {
    /// Backward-compatible single-key getter (`obox.workspace.get_configuration("key")`).
    pub fn get_configuration(&self, key: &str) -> Option<Value> {
        if let Ok(resp) = host_rpc("workspace.getConfiguration", json!({ "key": key })) {
            if let Some(val) = resp.get("value") {
                if !val.is_null() {
                    return Some(val.clone());
                }
            }
        }
        self.settings.get(key).cloned()
    }

    /// `@obox/api`-aligned `WorkspaceConfiguration` section handle (`get`, `has`, `inspect`, `update`).
    pub fn configuration(&self, section: Option<&str>) -> WorkspaceConfiguration {
        WorkspaceConfiguration {
            section: section.map(String::from),
            settings: self.settings.clone(),
            defaults: self.defaults.clone(),
        }
    }

    pub fn get_configuration_section(&self, section: Option<&str>) -> WorkspaceConfiguration {
        self.configuration(section)
    }

    pub fn update_configuration(&self, key: &str, value: Value) -> Result<(), String> {
        host_rpc(
            "workspace.updateConfiguration",
            json!({ "key": key, "value": value }),
        )?;
        self.on_did_change_configuration
            .fire(&ConfigurationChangeEvent::new(vec![key.to_string()]));
        Ok(())
    }
}

// ============================================================================
// 4. Extensions Namespace (`obox.extensions`)
// ============================================================================

#[derive(Clone, Default)]
pub struct ExtensionsApi {
    pub all: Vec<ExtensionInfo>,
    pub on_did_change: EventEmitter<()>,
}

impl ExtensionsApi {
    pub fn get_all(&self) -> Vec<ExtensionInfo> {
        if let Ok(resp) = host_rpc("extensions.all", json!({})) {
            if let Some(arr) = resp.get("extensions") {
                if let Ok(list) = serde_json::from_value::<Vec<ExtensionInfo>>(arr.clone()) {
                    return list;
                }
            }
        }
        self.all.clone()
    }

    pub fn get_extension(&self, extension_id: &str) -> Option<ExtensionInfo> {
        if let Ok(resp) = host_rpc(
            "extensions.getExtension",
            json!({ "extensionId": extension_id }),
        ) {
            if let Some(val) = resp.get("extension") {
                if !val.is_null() {
                    if let Ok(info) = serde_json::from_value::<ExtensionInfo>(val.clone()) {
                        return Some(info);
                    }
                }
            }
        }
        self.all.iter().find(|e| e.id == extension_id).cloned()
    }

    pub fn rescan(&self) -> Result<(), String> {
        host_rpc("extensions.rescan", json!({}))?;
        self.on_did_change.fire(&());
        Ok(())
    }
}

// ============================================================================
// 5. Env Namespace (`obox.env`)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct MstscLaunchOptions {
    pub host: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub port: Option<u16>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub username: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub password: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub domain: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub width: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub height: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fullscreen: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub admin: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct MstscLaunchResult {
    pub ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pid: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rdp_file_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

#[derive(Clone, Default)]
pub struct ClipboardApi;

impl ClipboardApi {
    pub fn read_text(&self) -> Result<String, String> {
        let resp = host_rpc("env.clipboard.readText", json!({}))?;
        Ok(resp
            .get("text")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string())
    }

    pub fn write_text(&self, value: &str) -> Result<(), String> {
        host_rpc("env.clipboard.writeText", json!({ "value": value }))?;
        Ok(())
    }
}

#[derive(Clone)]
pub struct EnvApi {
    pub app_name: String,
    pub language: String,
    pub platform: String,
    pub arch: String,
    pub is_electron: bool,
    pub machine_id: String,
    pub session_id: String,
    pub clipboard: ClipboardApi,
    pub on_did_change_language: EventEmitter<String>,
}

impl EnvApi {
    pub fn open_external(&self, url: &str) {
        let _ = host_rpc("env.openExternal", json!({ "url": url }));
    }

    pub fn open_path(&self, target_path: &str) {
        let _ = host_rpc("env.openPath", json!({ "path": target_path }));
    }

    pub fn show_item_in_folder(&self, target_path: &str) {
        let _ = host_rpc("env.showItemInFolder", json!({ "path": target_path }));
    }

    pub fn launch_mstsc(&self, options: &MstscLaunchOptions) -> Result<MstscLaunchResult, String> {
        let payload = serde_json::to_value(options).map_err(|e| e.to_string())?;
        let resp = host_rpc("env.launchMstsc", payload)?;
        Ok(serde_json::from_value(resp).unwrap_or(MstscLaunchResult {
            ok: true,
            pid: None,
            rdp_file_path: None,
            error: None,
        }))
    }
}

// ============================================================================
// 6. Apps Namespace (`obox.apps`)
// ============================================================================

#[derive(Clone, Default)]
pub struct AppsApi {
    apps_snapshot: Vec<Value>,
    pub on_did_change_apps: EventEmitter<()>,
}

impl AppsApi {
    pub fn get_all(&self) -> Vec<Value> {
        if let Ok(resp) = host_rpc("apps.getAll", json!({})) {
            if let Some(arr) = resp.get("apps").and_then(Value::as_array) {
                return arr.clone();
            }
        }
        self.apps_snapshot.clone()
    }

    pub fn open(&self, app_id: &str, mode: Option<&str>) {
        let _ = host_rpc("apps.open", json!({ "appId": app_id, "mode": mode }));
    }

    pub fn pin(&self, app_id: &str) {
        let _ = host_rpc("apps.pin", json!({ "appId": app_id }));
        self.on_did_change_apps.fire(&());
    }

    pub fn unpin(&self, app_id: &str) {
        let _ = host_rpc("apps.unpin", json!({ "appId": app_id }));
        self.on_did_change_apps.fire(&());
    }
}

// ============================================================================
// 7. Themes Namespace (`obox.themes`)
// ============================================================================

#[derive(Clone, Default)]
pub struct ThemesApi {
    themes_snapshot: Vec<Value>,
    active_theme_snapshot: Value,
    pub on_did_change_theme: EventEmitter<Value>,
}

impl ThemesApi {
    pub fn get_all(&self) -> Vec<Value> {
        if let Ok(resp) = host_rpc("themes.getAll", json!({})) {
            if let Some(arr) = resp.get("themes").and_then(Value::as_array) {
                return arr.clone();
            }
        }
        self.themes_snapshot.clone()
    }

    pub fn get_active_theme(&self) -> Value {
        if let Ok(resp) = host_rpc("themes.getActiveTheme", json!({})) {
            if let Some(theme) = resp.get("theme") {
                if !theme.is_null() {
                    return theme.clone();
                }
            }
        }
        self.active_theme_snapshot.clone()
    }

    pub fn set_theme(&self, theme_id: &str) {
        let _ = host_rpc("themes.setTheme", json!({ "themeId": theme_id }));
        self.on_did_change_theme.fire(&json!({ "id": theme_id }));
    }
}

// ============================================================================
// 8. Search Namespace (`obox.search`)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SearchProviderRegistration {
    pub id: String,
    pub title: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub placeholder: Option<String>,
    pub search_command: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub open_command: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reveal_command: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub status_command: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub incremental_command: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rebuild_command: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub priority: Option<i32>,
}

#[derive(Clone, Default)]
pub struct SearchApi {
    providers_snapshot: Vec<Value>,
    pub on_did_change_providers: EventEmitter<()>,
}

impl SearchApi {
    pub fn register_search_provider(&self, provider: &SearchProviderRegistration) -> Disposable {
        let _ = host_rpc(
            "search.registerSearchProvider",
            serde_json::to_value(provider).unwrap_or(Value::Null),
        );
        self.on_did_change_providers.fire(&());
        let id = provider.id.clone();
        Disposable::with_callback("searchProvider", id.clone(), move || {
            let _ = host_rpc("search.unregisterSearchProvider", json!({ "id": id }));
        })
    }

    pub fn get_providers(&self) -> Vec<Value> {
        if let Ok(resp) = host_rpc("search.getProviders", json!({})) {
            if let Some(arr) = resp.get("providers").and_then(Value::as_array) {
                return arr.clone();
            }
        }
        self.providers_snapshot.clone()
    }
}

// ============================================================================
// 9. Python Namespace (`obox.python`)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct PyExecOptions {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub globals: Option<HashMap<String, Value>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub timeout_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub force_native: Option<bool>,
}

#[derive(Clone, Default)]
pub struct MatplotlibApi {
    pub on_load_progress_emitter: EventEmitter<Value>,
}

impl MatplotlibApi {
    pub fn render_to_canvas(&self, options: Value) -> Result<Value, String> {
        host_rpc("python.matplotlib.renderToCanvas", options)
    }

    pub fn toolbar_action(&self, action: &str) -> Result<Value, String> {
        host_rpc("python.matplotlib.toolbarAction", json!({ "action": action }))
    }

    pub fn get_toolbar_state(&self) -> Result<Value, String> {
        host_rpc("python.matplotlib.getToolbarState", json!({}))
    }

    pub fn adjust_subplots(&self, params: Value) -> Result<Value, String> {
        host_rpc("python.matplotlib.adjustSubplots", params)
    }

    pub fn toggle_grid(&self, enabled: bool) -> Result<(), String> {
        host_rpc("python.matplotlib.toggleGrid", json!({ "enabled": enabled }))?;
        Ok(())
    }

    pub fn export_png_base64(&self, dpi: Option<u32>) -> Result<String, String> {
        let resp = host_rpc("python.matplotlib.exportPngBase64", json!({ "dpi": dpi }))?;
        Ok(resp
            .get("base64")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string())
    }

    pub fn on_load_progress<F>(&self, listener: F) -> Disposable
    where
        F: Fn(&Value) + Send + Sync + 'static,
    {
        self.on_load_progress_emitter.subscribe(listener)
    }
}

#[derive(Clone, Default)]
pub struct PythonApi {
    pub matplotlib: MatplotlibApi,
}

impl PythonApi {
    pub fn uses_matplotlib(&self, code: &str) -> bool {
        let lower = code.to_lowercase();
        lower.contains("matplotlib")
            || lower.contains("pyplot")
            || lower.contains("plt.")
            || lower.contains("pylab")
    }

    pub fn get_runtime_info(&self) -> Result<Value, String> {
        host_rpc("python.getRuntimeInfo", json!({}))
    }

    pub fn exec(&self, code: &str, options: Option<&PyExecOptions>) -> Result<Value, String> {
        host_rpc("python.exec", json!({ "code": code, "options": options }))
    }
}

// ============================================================================
// 10. Debug Namespace (`obox.debug`)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct DebugSessionConfig {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub breakpoints: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub open_dev_tools: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub break_on_error: Option<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct DebugLogFilter {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub extension_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub level: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub limit: Option<usize>,
}

#[derive(Clone, Default)]
pub struct DebugApi {
    pub on_did_receive_log: EventEmitter<Value>,
    pub on_did_start_debug_session: EventEmitter<Value>,
    pub on_did_terminate_debug_session: EventEmitter<Value>,
}

impl DebugApi {
    pub fn start_debugging(
        &self,
        extension_id: &str,
        config: Option<&DebugSessionConfig>,
    ) -> Result<Value, String> {
        let resp = host_rpc(
            "debug.startDebugging",
            json!({ "extensionId": extension_id, "config": config }),
        )?;
        self.on_did_start_debug_session.fire(&resp);
        Ok(resp)
    }

    pub fn stop_debugging(&self, session_id: Option<&str>) -> Result<(), String> {
        let resp = host_rpc("debug.stopDebugging", json!({ "sessionId": session_id }))?;
        self.on_did_terminate_debug_session.fire(&resp);
        Ok(())
    }

    pub fn get_active_sessions(&self) -> Vec<Value> {
        host_rpc("debug.getActiveSessions", json!({}))
            .ok()
            .and_then(|v| v.get("sessions").and_then(Value::as_array).cloned())
            .unwrap_or_default()
    }

    pub fn log(
        &self,
        extension_id: &str,
        level: &str,
        message: &str,
        data: Option<Value>,
        duration_ms: Option<f64>,
    ) -> Value {
        let entry = json!({
            "extensionId": extension_id,
            "level": level,
            "message": message,
            "data": data,
            "durationMs": duration_ms
        });
        let resp = host_rpc("debug.log", entry.clone()).unwrap_or(entry);
        self.on_did_receive_log.fire(&resp);
        resp
    }

    pub fn trace<T, F>(&self, extension_id: &str, label: &str, f: F) -> Result<T, String>
    where
        F: FnOnce() -> Result<T, String>,
    {
        let started = Instant::now();
        let res = f();
        let elapsed = started.elapsed().as_secs_f64() * 1000.0;
        match &res {
            Ok(_) => {
                self.log(extension_id, "debug", &format!("[trace] {label}"), None, Some(elapsed));
            }
            Err(err) => {
                self.log(
                    extension_id,
                    "error",
                    &format!("[trace] {label} failed: {err}"),
                    None,
                    Some(elapsed),
                );
            }
        }
        res
    }

    pub fn get_logs(&self, filter: Option<&DebugLogFilter>) -> Vec<Value> {
        host_rpc("debug.getLogs", json!({ "filter": filter }))
            .ok()
            .and_then(|v| v.get("logs").and_then(Value::as_array).cloned())
            .unwrap_or_default()
    }

    pub fn clear_logs(&self, extension_id: Option<&str>) {
        let _ = host_rpc("debug.clearLogs", json!({ "extensionId": extension_id }));
    }

    pub fn inspect_extension(&self, extension_id: &str) -> Option<Value> {
        host_rpc(
            "debug.inspectExtension",
            json!({ "extensionId": extension_id }),
        )
        .ok()
        .and_then(|v| v.get("snapshot").cloned())
        .filter(|v| !v.is_null())
    }

    pub fn list_extension_snapshots(&self) -> Vec<Value> {
        host_rpc("debug.listExtensionSnapshots", json!({}))
            .ok()
            .and_then(|v| v.get("snapshots").and_then(Value::as_array).cloned())
            .unwrap_or_default()
    }

    pub fn reload_extension(&self, extension_id: &str) -> Result<bool, String> {
        let resp = host_rpc(
            "debug.reloadExtension",
            json!({ "extensionId": extension_id }),
        )?;
        Ok(resp.get("ok").and_then(Value::as_bool).unwrap_or(true))
    }

    pub fn evaluate_command(&self, command_id: &str, args: Vec<Value>) -> Result<Value, String> {
        host_rpc(
            "debug.evaluateCommand",
            json!({ "commandId": command_id, "args": args }),
        )
    }

    pub fn open_dev_tools(&self, mode: Option<&str>) -> Result<bool, String> {
        let resp = host_rpc("debug.openDevTools", json!({ "mode": mode }))?;
        Ok(resp.get("ok").and_then(Value::as_bool).unwrap_or(true))
    }

    pub fn toggle_dev_tools(&self) -> Result<bool, String> {
        let resp = host_rpc("debug.toggleDevTools", json!({}))?;
        Ok(resp.get("ok").and_then(Value::as_bool).unwrap_or(true))
    }

    pub fn get_runtime_metrics(&self) -> Result<Value, String> {
        host_rpc("debug.getRuntimeMetrics", json!({}))
    }

    pub fn open_debug_panel(&self, extension_id: Option<&str>) {
        let _ = host_rpc("debug.openDebugPanel", json!({ "extensionId": extension_id }));
    }

    pub fn close_debug_panel(&self) {
        let _ = host_rpc("debug.closeDebugPanel", json!({}));
    }
}

// ============================================================================
// 11. Native Namespace (`obox.native`: tasks, render, compute)
// ============================================================================

#[derive(Clone, Default)]
pub struct NativeTasksApi;

impl NativeTasksApi {
    pub fn submit(&self, kind: &str, payload: Option<Value>) -> Result<Value, String> {
        host_rpc("native.tasks.submit", json!({ "kind": kind, "payload": payload }))
    }

    pub fn get(&self, task_id: &str) -> Result<Option<Value>, String> {
        let resp = host_rpc("native.tasks.get", json!({ "taskId": task_id }))?;
        Ok(resp.get("task").cloned().filter(|v| !v.is_null()))
    }

    pub fn list(&self) -> Result<Vec<Value>, String> {
        let resp = host_rpc("native.tasks.list", json!({}))?;
        Ok(resp
            .get("tasks")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default())
    }

    pub fn cancel(&self, task_id: &str) -> Result<bool, String> {
        let resp = host_rpc("native.tasks.cancel", json!({ "taskId": task_id }))?;
        Ok(resp.get("cancelled").and_then(Value::as_bool).unwrap_or(false))
    }

    pub fn clear_finished(&self) -> Result<u32, String> {
        let resp = host_rpc("native.tasks.clearFinished", json!({}))?;
        Ok(resp.get("cleared").and_then(Value::as_u64).unwrap_or(0) as u32)
    }

    pub fn wait_for(
        &self,
        task_id: &str,
        poll_interval_ms: Option<u64>,
        timeout_ms: Option<u64>,
    ) -> Result<Value, String> {
        let interval = Duration::from_millis(poll_interval_ms.unwrap_or(100).max(10));
        let deadline = Instant::now() + Duration::from_millis(timeout_ms.unwrap_or(60_000));
        loop {
            if let Some(snap) = self.get(task_id)? {
                let status = snap.get("status").and_then(Value::as_str).unwrap_or("");
                if matches!(status, "completed" | "failed" | "cancelled") {
                    return Ok(snap);
                }
            }
            if Instant::now() >= deadline {
                return Err(format!("Timed out waiting for background task {task_id}"));
            }
            std::thread::sleep(interval);
        }
    }
}

#[derive(Clone, Default)]
pub struct NativeRenderApi;

impl NativeRenderApi {
    pub fn waveform(&self, options: Value) -> Result<Value, String> {
        host_rpc("native.render.waveform", options)
    }

    pub fn heatmap(&self, options: Value) -> Result<Value, String> {
        host_rpc("native.render.heatmap", options)
    }

    pub fn process_rgba(
        &self,
        rgba: &[u8],
        width: u32,
        height: u32,
        options: Value,
    ) -> Result<Value, String> {
        host_rpc(
            "native.render.processRgba",
            json!({
                "rgba": rgba,
                "width": width,
                "height": height,
                "options": options
            }),
        )
    }

    pub fn encode_png(&self, rgba: &[u8], width: u32, height: u32) -> Result<Vec<u8>, String> {
        let resp = host_rpc(
            "native.render.encodePng",
            json!({ "rgba": rgba, "width": width, "height": height }),
        )?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("encodePng failed")
                .to_string());
        }
        let bytes = resp
            .get("png")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|v| v.as_u64().map(|n| n as u8))
                    .collect()
            })
            .unwrap_or_default();
        Ok(bytes)
    }

    pub fn draw_frame_to_canvas(&self, canvas_id: &str, frame: Value) -> Result<bool, String> {
        let resp = host_rpc(
            "native.render.drawFrameToCanvas",
            json!({ "canvasId": canvas_id, "frame": frame }),
        )?;
        Ok(resp.get("ok").and_then(Value::as_bool).unwrap_or(false))
    }
}

#[derive(Clone, Default)]
pub struct NativeComputeApi;

impl NativeComputeApi {
    pub fn get_backend_info(&self) -> Result<Value, String> {
        host_rpc("native.compute.getBackendInfo", json!({}))
    }

    pub fn fuzzy_search(
        &self,
        query: &str,
        items: &[Value],
        limit: Option<usize>,
    ) -> Result<Value, String> {
        host_rpc(
            "native.compute.fuzzySearch",
            json!({ "query": query, "items": items, "limit": limit }),
        )
    }

    pub fn lttb_downsample(
        &self,
        xs: &[f64],
        ys: &[f64],
        threshold: usize,
    ) -> Result<Value, String> {
        host_rpc(
            "native.compute.lttbDownsample",
            json!({ "xs": xs, "ys": ys, "threshold": threshold }),
        )
    }

    pub fn format_json(&self, raw: &str, indent: Option<usize>) -> Result<Value, String> {
        host_rpc(
            "native.compute.formatJson",
            json!({ "raw": raw, "indent": indent.unwrap_or(2) }),
        )
    }

    pub fn filter_text_lines(
        &self,
        text: &str,
        pattern: &str,
        case_sensitive: bool,
        max_matches: Option<usize>,
    ) -> Result<Value, String> {
        host_rpc(
            "native.compute.filterTextLines",
            json!({
                "text": text,
                "pattern": pattern,
                "caseSensitive": case_sensitive,
                "maxMatches": max_matches
            }),
        )
    }
}

#[derive(Clone, Default)]
pub struct NativeApi {
    pub tasks: NativeTasksApi,
    pub render: NativeRenderApi,
    pub compute: NativeComputeApi,
}

impl NativeApi {
    pub fn get_info(&self) -> Result<Value, String> {
        host_rpc("native.getInfo", json!({}))
    }
}

// ============================================================================
// 12. Local SQLite3 Database Namespace (`obox.db`)
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct DbRunResponse {
    pub ok: bool,
    #[serde(default)]
    pub changes: u64,
    #[serde(default)]
    pub last_insert_rowid: i64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

#[derive(Clone)]
pub struct OboxDatabaseHandle {
    pub extension_id: String,
    pub db_name: String,
    pub db_path: String,
    pub engine: String,
}

impl OboxDatabaseHandle {
    pub fn exec(&self, sql: &str) -> Result<bool, String> {
        let resp = host_rpc(
            "db.exec",
            json!({
                "extensionId": self.extension_id,
                "dbName": self.db_name,
                "sql": sql
            }),
        )?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("db.exec failed")
                .to_string());
        }
        Ok(true)
    }

    pub fn run(&self, sql: &str, params: &[Value]) -> Result<DbRunResponse, String> {
        let resp = host_rpc(
            "db.run",
            json!({
                "extensionId": self.extension_id,
                "dbName": self.db_name,
                "sql": sql,
                "params": params
            }),
        )?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("db.run failed")
                .to_string());
        }
        Ok(serde_json::from_value(resp).unwrap_or(DbRunResponse {
            ok: true,
            changes: 0,
            last_insert_rowid: 0,
            error: None,
        }))
    }

    pub fn query(&self, sql: &str, params: &[Value]) -> Result<Vec<Value>, String> {
        let resp = host_rpc(
            "db.query",
            json!({
                "extensionId": self.extension_id,
                "dbName": self.db_name,
                "sql": sql,
                "params": params
            }),
        )?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("db.query failed")
                .to_string());
        }
        Ok(resp
            .get("rows")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default())
    }

    pub fn get(&self, sql: &str, params: &[Value]) -> Result<Option<Value>, String> {
        let rows = self.query(sql, params)?;
        Ok(rows.into_iter().next())
    }

    pub fn close(&self) -> Result<bool, String> {
        let resp = host_rpc(
            "db.close",
            json!({
                "extensionId": self.extension_id,
                "dbName": self.db_name
            }),
        )?;
        Ok(resp.get("ok").and_then(Value::as_bool).unwrap_or(true))
    }
}

#[derive(Clone, Default)]
pub struct DbApi;

impl DbApi {
    pub fn open(
        &self,
        extension_id: &str,
        db_name: Option<&str>,
    ) -> Result<OboxDatabaseHandle, String> {
        let name = db_name.unwrap_or("data.db");
        let resp = host_rpc(
            "db.open",
            json!({ "extensionId": extension_id, "dbName": name }),
        )?;
        if resp.get("ok").and_then(Value::as_bool) == Some(false) {
            return Err(resp
                .get("error")
                .and_then(Value::as_str)
                .unwrap_or("db.open failed")
                .to_string());
        }
        Ok(OboxDatabaseHandle {
            extension_id: extension_id.to_string(),
            db_name: name.to_string(),
            db_path: resp
                .get("dbPath")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string(),
            engine: resp
                .get("engine")
                .and_then(Value::as_str)
                .unwrap_or("rust-sqlite")
                .to_string(),
        })
    }

    pub fn exec(
        &self,
        extension_id: &str,
        sql: &str,
        db_name: Option<&str>,
    ) -> Result<bool, String> {
        let handle = self.open(extension_id, db_name)?;
        handle.exec(sql)
    }

    pub fn run(
        &self,
        extension_id: &str,
        sql: &str,
        params: &[Value],
        db_name: Option<&str>,
    ) -> Result<DbRunResponse, String> {
        let handle = self.open(extension_id, db_name)?;
        handle.run(sql, params)
    }

    pub fn query(
        &self,
        extension_id: &str,
        sql: &str,
        params: &[Value],
        db_name: Option<&str>,
    ) -> Result<Vec<Value>, String> {
        let handle = self.open(extension_id, db_name)?;
        handle.query(sql, params)
    }

    pub fn get(
        &self,
        extension_id: &str,
        sql: &str,
        params: &[Value],
        db_name: Option<&str>,
    ) -> Result<Option<Value>, String> {
        let handle = self.open(extension_id, db_name)?;
        handle.get(sql, params)
    }

    pub fn close(&self, extension_id: &str, db_name: Option<&str>) -> Result<bool, String> {
        let name = db_name.unwrap_or("data.db");
        let resp = host_rpc(
            "db.close",
            json!({ "extensionId": extension_id, "dbName": name }),
        )?;
        Ok(resp.get("ok").and_then(Value::as_bool).unwrap_or(true))
    }
}

// ============================================================================
// Top-level `OboxApi` (100% parity with all 13 @obox/api namespaces)
// ============================================================================

#[derive(Clone)]
pub struct OboxApi {
    pub version: String,
    pub commands: CommandsApi,
    pub window: WindowApi,
    pub workspace: WorkspaceApi,
    pub extensions: ExtensionsApi,
    pub env: EnvApi,
    pub l10n: OboxL10n,
    pub apps: AppsApi,
    pub themes: ThemesApi,
    pub search: SearchApi,
    pub python: PythonApi,
    pub debug: DebugApi,
    pub native: NativeApi,
    pub db: DbApi,
}

impl OboxApi {
    pub fn from_snapshot(snap: &ContextSnapshot) -> Self {
        let active_theme_id = snap
            .active_theme
            .get("id")
            .and_then(Value::as_str)
            .unwrap_or("dark")
            .to_string();
        let active_theme_kind = if snap
            .active_theme
            .get("mode")
            .and_then(Value::as_str)
            .map(|m| m.eq_ignore_ascii_case("light"))
            .unwrap_or(false)
        {
            ColorThemeKind::Light
        } else {
            ColorThemeKind::Dark
        };
        let active_theme_tokens = snap
            .active_theme
            .get("tokens")
            .cloned()
            .unwrap_or(Value::Null);

        let window_state = WindowState {
            focused: snap
                .window_state
                .get("focused")
                .and_then(Value::as_bool)
                .unwrap_or(true),
            maximized: snap
                .window_state
                .get("maximized")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            pinned: snap
                .window_state
                .get("pinned")
                .and_then(Value::as_bool)
                .unwrap_or(false),
        };

        let extensions_list: Vec<ExtensionInfo> = snap
            .extensions
            .iter()
            .filter_map(|v| serde_json::from_value::<ExtensionInfo>(v.clone()).ok())
            .collect();

        Self {
            version: "1.0.0".to_string(),
            commands: CommandsApi,
            window: WindowApi {
                active_color_theme: ColorTheme {
                    id: active_theme_id,
                    kind: active_theme_kind,
                    tokens: active_theme_tokens,
                },
                state: window_state,
                on_did_open_window: EventEmitter::new(),
                on_did_close_window: EventEmitter::new(),
                on_did_change_active_color_theme: EventEmitter::new(),
                on_did_change_window_state: EventEmitter::new(),
            },
            workspace: WorkspaceApi {
                settings: snap.settings.clone(),
                defaults: snap.default_settings.clone(),
                fs: WorkspaceFileSystem,
                extensions_path: snap.extensions_path.clone(),
                user_extensions_path: snap.user_extensions_path.clone(),
                on_did_change_configuration: EventEmitter::new(),
            },
            extensions: ExtensionsApi {
                all: extensions_list,
                on_did_change: EventEmitter::new(),
            },
            env: EnvApi {
                app_name: "obox".to_string(),
                language: snap.locale.clone(),
                platform: snap.platform.clone(),
                arch: snap.arch.clone(),
                is_electron: true,
                machine_id: snap.machine_id.clone(),
                session_id: snap.session_id.clone(),
                clipboard: ClipboardApi,
                on_did_change_language: EventEmitter::new(),
            },
            l10n: OboxL10n {
                locale: snap.locale.clone(),
                bundle: snap.l10n_bundle.clone(),
            },
            apps: AppsApi {
                apps_snapshot: snap.apps.clone(),
                on_did_change_apps: EventEmitter::new(),
            },
            themes: ThemesApi {
                themes_snapshot: snap.themes.clone(),
                active_theme_snapshot: snap.active_theme.clone(),
                on_did_change_theme: EventEmitter::new(),
            },
            search: SearchApi {
                providers_snapshot: snap.search_providers.clone(),
                on_did_change_providers: EventEmitter::new(),
            },
            python: PythonApi::default(),
            debug: DebugApi::default(),
            native: NativeApi::default(),
            db: DbApi,
        }
    }
}

// ============================================================================
// C-ABI Dispatch Helpers & Export Macro
// ============================================================================

#[doc(hidden)]
pub fn to_c_string(s: String) -> *mut c_char {
    CString::new(s)
        .unwrap_or_else(|_| {
            CString::new("{\"ok\":false,\"error\":\"Invalid NUL in string\"}").unwrap()
        })
        .into_raw()
}

#[doc(hidden)]
pub unsafe fn free_c_string(ptr: *mut c_char) {
    if !ptr.is_null() {
        let _ = CString::from_raw(ptr);
    }
}

#[doc(hidden)]
pub unsafe fn read_c_str(ptr: *const c_char) -> String {
    if ptr.is_null() {
        return String::new();
    }
    CStr::from_ptr(ptr).to_string_lossy().into_owned()
}

/// Executes a Rust extension's `activate` lifecycle handler over the obox C-ABI.
pub unsafe fn dispatch_activate<F>(
    ctx_json: *const c_char,
    vtable: OboxHostVTable,
    handler: F,
) -> *mut c_char
where
    F: FnOnce(&mut ExtensionContext, &OboxApi) -> Result<Value, String>,
{
    set_host_vtable(Some(vtable));
    clear_command_handlers();
    let raw = unsafe { read_c_str(ctx_json) };
    let snap: ContextSnapshot = match serde_json::from_str(&raw) {
        Ok(s) => s,
        Err(err) => {
            return to_c_string(
                json!({
                    "ok": false,
                    "error": format!("Invalid ExtensionContext JSON: {err}")
                })
                .to_string(),
            );
        }
    };
    let api = OboxApi::from_snapshot(&snap);
    let mut ctx = ExtensionContext::from_snapshot(snap);
    match handler(&mut ctx, &api) {
        Ok(exports) => to_c_string(json!({ "ok": true, "exports": exports }).to_string()),
        Err(err) => to_c_string(json!({ "ok": false, "error": err }).to_string()),
    }
}

/// Executes a registered command inside a Rust extension over the obox C-ABI.
pub unsafe fn dispatch_invoke_command(
    cmd_id: *const c_char,
    args_json: *const c_char,
) -> *mut c_char {
    let cmd = unsafe { read_c_str(cmd_id) };
    let raw_args = unsafe { read_c_str(args_json) };
    let args: Vec<Value> = serde_json::from_str(&raw_args).unwrap_or_default();
    match invoke_registered_command(&cmd, &args) {
        Ok(result) => to_c_string(json!({ "ok": true, "result": result }).to_string()),
        Err(err) => to_c_string(json!({ "ok": false, "error": err }).to_string()),
    }
}

/// Executes a Rust extension's `deactivate` lifecycle handler over the obox C-ABI.
pub unsafe fn dispatch_deactivate<F>(handler: F) -> *mut c_char
where
    F: FnOnce(),
{
    handler();
    clear_command_handlers();
    set_host_vtable(None);
    to_c_string(json!({ "ok": true }).to_string())
}

/// Export standard obox C-ABI lifecycle entrypoints (`activate` + `deactivate`) from a Rust extension crate.
#[macro_export]
macro_rules! obox_export_extension {
    ($activate_fn:path, $deactivate_fn:path) => {
        #[no_mangle]
        pub extern "C" fn obox_ext_abi_version() -> u32 {
            $crate::OBOX_EXT_ABI_VERSION
        }

        #[no_mangle]
        pub unsafe extern "C" fn obox_ext_activate(
            ctx_json: *const ::std::os::raw::c_char,
            vtable: $crate::OboxHostVTable,
        ) -> *mut ::std::os::raw::c_char {
            unsafe { $crate::dispatch_activate(ctx_json, vtable, $activate_fn) }
        }

        #[no_mangle]
        pub unsafe extern "C" fn obox_ext_invoke_command(
            cmd_id: *const ::std::os::raw::c_char,
            args_json: *const ::std::os::raw::c_char,
        ) -> *mut ::std::os::raw::c_char {
            unsafe { $crate::dispatch_invoke_command(cmd_id, args_json) }
        }

        #[no_mangle]
        pub unsafe extern "C" fn obox_ext_deactivate() -> *mut ::std::os::raw::c_char {
            unsafe { $crate::dispatch_deactivate($deactivate_fn) }
        }

        #[no_mangle]
        pub unsafe extern "C" fn obox_ext_free_string(ptr: *mut ::std::os::raw::c_char) {
            unsafe { $crate::free_c_string(ptr) };
        }

        #[doc(hidden)]
        pub mod __obox_ext_exports {
            #[no_mangle]
            pub unsafe extern "C" fn activate(
                ctx_json: *const ::std::os::raw::c_char,
                vtable: $crate::OboxHostVTable,
            ) -> *mut ::std::os::raw::c_char {
                unsafe { super::obox_ext_activate(ctx_json, vtable) }
            }

            #[no_mangle]
            pub unsafe extern "C" fn deactivate() -> *mut ::std::os::raw::c_char {
                unsafe { super::obox_ext_deactivate() }
            }
        }
    };
}
