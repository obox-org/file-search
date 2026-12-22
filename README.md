# 全盘文件搜索 (`file-search.community`)

仿 Everything 的全盘极速文件与目录模糊搜索 Rust 原生扩展，包含独立微前端搜索应用并自动注册到 obox 搜索栏（及独立快捷搜索框），同时在 obox 设置中提供实时索引状态与手动重建控制。

Installable Everything-style full-disk fuzzy file & directory search Rust native extension for **obox**. Includes a standalone micro-frontend search app, registers directly into the obox search bar and standalone quick launcher, and exposes live indexing progress & rebuild controls in obox Settings.

- **Extension ID**: `file-search.community`
- **Author**: `community`
- **Runtime**: `rust` (`index.dll` / `index.so` / `index.dylib` + `index.rlib`)
- **Version**: `v1.0.2`

## 安装 / Install

前往 [GitHub Releases](https://github.com/obox-org/file-search/releases) 下载对应系统架构的 `.oix` 安装包，直接拖入 **obox → 扩展管理** 安装即可：

| Platform | Architecture | Package |
| --- | --- | --- |
| Windows | x86_64 (x64) | `file-search.community-1.0.2-win32-x64.oix` |
| Windows | ARM64 | `file-search.community-1.0.2-win32-arm64.oix` |
| macOS | Apple Silicon (arm64) | `file-search.community-1.0.2-darwin-arm64.oix` |
| macOS | Intel (x64) | `file-search.community-1.0.2-darwin-x64.oix` |
| Linux | x86_64 (x64) | `file-search.community-1.0.2-linux-x64.oix` |
| Linux | ARM64 | `file-search.community-1.0.2-linux-arm64.oix` |

## 搜索语法 / Search Syntax

- 直接输入文件名或目录名关键词（支持多词模糊匹配）
- `dir:` / `folder:` — 仅匹配目录
- `file:` — 仅匹配文件
- `ext:pdf;docx` 或 `*.rs` — 按扩展名过滤
- `path:projects` — 按完整路径匹配

> 在 obox 搜索栏中直接输入即可进行全盘文件模糊搜索；使用 `>` 前缀可调用 obox 命令与扩展命令。

## 本地构建 / Build `.oix`

```bash
python3 scripts/build_oix.py
# Or specify explicit target:
python3 scripts/build_oix.py --target win32-x64 --rust-target x86_64-pc-windows-msvc
```

## Index storage

Version 1.0.2 stores directory blocks in file-search-v3.sqlite under global extension storage. It imports available legacy caches without loading the old inverted index. If an upgrade removed the previous extension-local cache, the extension rebuilds it on first use.
