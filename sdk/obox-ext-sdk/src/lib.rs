use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::os::raw::c_char;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};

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
}

type CommandHandler = Arc<dyn Fn(&[Value]) -> Result<Value, String> + Send + Sync>;

static HOST_VTABLE: OnceLock<Mutex<Option<OboxHostVTable>>> = OnceLock::new();
static COMMAND_HANDLERS: OnceLock<Mutex<HashMap<String, CommandHandler>>> = OnceLock::new();

fn vtable_slot() -> &'static Mutex<Option<OboxHostVTable>> {
    HOST_VTABLE.get_or_init(|| Mutex::new(None))
}

fn command_registry() -> &'static Mutex<HashMap<String, CommandHandler>> {
    COMMAND_HANDLERS.get_or_init(|| Mutex::new(HashMap::new()))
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

#[derive(Clone, Default)]
pub struct Disposable {
    pub id: String,
    pub kind: String,
}

#[derive(Clone)]
pub struct GlobalMemento {
    extension_id: String,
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

    pub fn update(&self, key: &str, value: Value) -> Result<(), String> {
        host_rpc(
            "context.globalState.update",
            json!({ "extensionId": self.extension_id, "key": key, "value": value }),
        )?;
        Ok(())
    }
}

#[derive(Clone)]
pub struct SecretStorage {
    extension_id: String,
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
        Ok(())
    }

    pub fn delete(&self, key: &str) -> Result<(), String> {
        host_rpc(
            "context.secrets.delete",
            json!({ "extensionId": self.extension_id, "key": key }),
        )?;
        Ok(())
    }
}

#[derive(Clone)]
pub struct ExtensionLogger {
    extension_id: String,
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

#[derive(Clone)]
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
}

/// VS Code / obox TypeScript-aligned `ExtensionContext` for Rust extensions.
pub struct ExtensionContext {
    pub extension_id: String,
    pub extension_name: String,
    pub author: String,
    pub is_system: bool,
    pub extension_path: String,
    pub global_storage_path: String,
    pub log_path: String,
    pub subscriptions: Vec<Disposable>,
    pub global_state: GlobalMemento,
    pub secrets: SecretStorage,
    pub l10n: OboxL10n,
    pub logger: ExtensionLogger,
}

impl ExtensionContext {
    pub fn from_snapshot(snap: ContextSnapshot) -> Self {
        let ext_id = snap.extension_id.clone();
        Self {
            extension_id: ext_id.clone(),
            extension_name: snap.extension_name,
            author: snap.author,
            is_system: snap.is_system,
            extension_path: snap.extension_path,
            global_storage_path: snap.global_storage_path,
            log_path: snap.log_path,
            subscriptions: Vec::new(),
            global_state: GlobalMemento {
                extension_id: ext_id.clone(),
            },
            secrets: SecretStorage {
                extension_id: ext_id.clone(),
            },
            l10n: OboxL10n {
                locale: snap.locale,
                bundle: snap.l10n_bundle,
            },
            logger: ExtensionLogger {
                extension_id: ext_id,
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
        Disposable {
            id: command.to_string(),
            kind: "command".to_string(),
        }
    }

    pub fn execute_command(&self, command: &str, args: Vec<Value>) -> Result<Value, String> {
        host_rpc(
            "commands.executeCommand",
            json!({ "command": command, "args": args }),
        )
    }
}

#[derive(Clone, Default)]
pub struct WindowApi;

impl WindowApi {
    pub fn show_information_message(&self, message: &str) {
        let _ = host_rpc("window.showInformationMessage", json!({ "message": message }));
    }

    pub fn show_warning_message(&self, message: &str) {
        let _ = host_rpc("window.showWarningMessage", json!({ "message": message }));
    }

    pub fn show_error_message(&self, message: &str) {
        let _ = host_rpc("window.showErrorMessage", json!({ "message": message }));
    }

    pub fn set_status_bar_message(&self, id: &str, text: &str, tooltip: Option<&str>) {
        let _ = host_rpc(
            "window.upsertStatusBarItem",
            json!({ "id": id, "text": text, "tooltip": tooltip }),
        );
    }
}

#[derive(Clone)]
pub struct WorkspaceApi {
    settings: HashMap<String, Value>,
}

impl WorkspaceApi {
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

    pub fn update_configuration(&self, key: &str, value: Value) -> Result<(), String> {
        host_rpc(
            "workspace.updateConfiguration",
            json!({ "key": key, "value": value }),
        )?;
        Ok(())
    }
}

#[derive(Clone)]
pub struct EnvApi {
    pub language: String,
    pub platform: String,
    pub arch: String,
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
}

#[derive(Clone, Default)]
pub struct AppsApi;

impl AppsApi {
    pub fn open(&self, app_id: &str, mode: Option<&str>) {
        let _ = host_rpc("apps.open", json!({ "appId": app_id, "mode": mode }));
    }
}

#[derive(Clone, Default)]
pub struct ThemesApi;

impl ThemesApi {
    pub fn set_theme(&self, theme_id: &str) {
        let _ = host_rpc("themes.setTheme", json!({ "themeId": theme_id }));
    }
}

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
pub struct SearchApi;

impl SearchApi {
    pub fn register_search_provider(&self, provider: &SearchProviderRegistration) -> Disposable {
        let _ = host_rpc(
            "search.registerSearchProvider",
            serde_json::to_value(provider).unwrap_or(Value::Null),
        );
        Disposable {
            id: provider.id.clone(),
            kind: "searchProvider".to_string(),
        }
    }
}

/// Top-level `OboxApi` matching TypeScript/JavaScript `OboxAPI` namespaces.
pub struct OboxApi {
    pub version: String,
    pub commands: CommandsApi,
    pub window: WindowApi,
    pub workspace: WorkspaceApi,
    pub env: EnvApi,
    pub apps: AppsApi,
    pub themes: ThemesApi,
    pub search: SearchApi,
}

impl OboxApi {
    pub fn from_snapshot(snap: &ContextSnapshot) -> Self {
        Self {
            version: "1.0.0".to_string(),
            commands: CommandsApi,
            window: WindowApi,
            workspace: WorkspaceApi {
                settings: snap.settings.clone(),
            },
            env: EnvApi {
                language: snap.locale.clone(),
                platform: snap.platform.clone(),
                arch: snap.arch.clone(),
            },
            apps: AppsApi,
            themes: ThemesApi,
            search: SearchApi,
        }
    }
}

#[doc(hidden)]
pub fn to_c_string(s: String) -> *mut c_char {
    CString::new(s)
        .unwrap_or_else(|_| CString::new("{\"ok\":false,\"error\":\"Invalid NUL in string\"}").unwrap())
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
///
/// The compiled `index.dll` / `index.so` / `index.dylib` / `index.rlib` exports both canonical
/// `activate` / `deactivate` C-ABI symbols and `obox_ext_activate` / `obox_ext_deactivate` aliases.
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

        /// Canonical unmangled `activate` and `deactivate` symbols exported directly into
        /// `index.dll` / `index.so` / `index.dylib` / `index.rlib` without colliding with
        /// crate-root Rust functions named `activate` / `deactivate`.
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
