#!/usr/bin/env python3
"""Compile the Rust native extension and package it as a platform-tagged .oix archive."""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

for _stream in (sys.stdout, sys.stderr):
    if hasattr(_stream, "reconfigure"):
        try:
            _stream.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "dist-oix"

VALID_TARGETS: dict[str, str] = {
    "win32-x64": "win32-x64",
    "win-x64": "win32-x64",
    "windows-x64": "win32-x64",
    "win32-arm64": "win32-arm64",
    "win-arm64": "win32-arm64",
    "windows-arm64": "win32-arm64",
    "darwin-x64": "darwin-x64",
    "macos-x64": "darwin-x64",
    "darwin-arm64": "darwin-arm64",
    "macos-arm64": "darwin-arm64",
    "linux-x64": "linux-x64",
    "linux-arm64": "linux-arm64",
    "linux": "linux",
    "macos": "macos",
}

IGNORED_DIRS = {".git", ".github", "dist-oix", "node_modules", "scripts", "src", "sdk", "target", "__pycache__"}
IGNORED_ROOT_FILES = {".gitignore", "README.md", "LICENSE", "Cargo.toml", "Cargo.lock"}


def detect_host_target() -> str:
    sys_name = platform.system().lower()
    machine = platform.machine().lower()
    arch = "arm64" if machine in {"arm64", "aarch64"} else "x64"
    if sys_name == "windows":
        return f"win32-{arch}"
    if sys_name == "darwin":
        return f"darwin-{arch}"
    return f"linux-{arch}"


def normalize_target(raw: str) -> str:
    key = raw.strip().lower().replace("_", "-")
    if key in {"win", "win32", "windows"}:
        raise SystemExit(
            f"Invalid target '{raw}': Windows Rust extensions must specify architecture (win32-x64 or win32-arm64)."
        )
    normalized = VALID_TARGETS.get(key)
    if not normalized:
        raise SystemExit(f"Unsupported target '{raw}'. Supported: {', '.join(sorted(set(VALID_TARGETS.values())))}")
    return normalized


def dll_extension_for(target: str, rust_target: str | None) -> str:
    if (rust_target and "windows" in rust_target) or target.startswith("win32"):
        return ".dll"
    if (rust_target and "apple-darwin" in rust_target) or target.startswith("darwin") or target == "macos":
        return ".dylib"
    return ".so"


def compile_rust(target: str, rust_target: str | None) -> list[Path]:
    cmd = ["cargo", "build", "--release", "--manifest-path", str(ROOT / "Cargo.toml")]
    if rust_target:
        cmd.extend(["--target", rust_target])
    print(f"[rust] $ {' '.join(cmd)}", flush=True)
    res = subprocess.run(cmd, cwd=str(ROOT))
    if res.returncode != 0:
        raise SystemExit(res.returncode)

    release_dir = ROOT / "target" / rust_target / "release" if rust_target else ROOT / "target" / "release"
    if not release_dir.is_dir():
        raise SystemExit(f"Rust release output directory not found: {release_dir}")

    for stale in ("index.dll", "index.so", "index.dylib", "index.rlib"):
        p = ROOT / stale
        if p.is_file():
            p.unlink()

    dll_ext = dll_extension_for(target, rust_target)
    cdylibs = [
        p
        for p in sorted(release_dir.iterdir())
        if p.is_file() and p.suffix.lower() == dll_ext and not p.name.startswith("build_script")
    ]
    if not cdylibs:
        raise SystemExit(f"No compiled {dll_ext} artifact found in {release_dir}")

    produced: list[Path] = []
    dest_cdylib = ROOT / f"index{dll_ext}"
    shutil.copy2(cdylibs[0], dest_cdylib)
    produced.append(dest_cdylib)
    print(f"[rust] Copied {cdylibs[0].name} -> {dest_cdylib.name} ({dest_cdylib.stat().st_size:,} bytes)", flush=True)

    rlibs = [p for p in sorted(release_dir.iterdir()) if p.is_file() and p.suffix.lower() == ".rlib"]
    if rlibs:
        dest_rlib = ROOT / "index.rlib"
        shutil.copy2(rlibs[0], dest_rlib)
        produced.append(dest_rlib)
        print(f"[rust] Copied {rlibs[0].name} -> {dest_rlib.name} ({dest_rlib.stat().st_size:,} bytes)", flush=True)

    return produced


def pack_oix(target: str) -> Path:
    manifest = json.loads((ROOT / "manifest.json").read_text(encoding="utf-8"))
    ext_id = str(manifest["id"]).strip()
    author = str(manifest["author"]).strip()
    version = str(manifest.get("version", "1.0.0")).strip()

    if author.lower() == "obox" or ext_id.lower().endswith(".obox"):
        raise SystemExit("Refused: system extensions cannot be packaged as .oix")

    manifest["target"] = target
    manifest.pop("targets", None)
    manifest_bytes = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_file = OUT_DIR / f"{ext_id}-{version}-{target}.oix"

    count = 0
    with zipfile.ZipFile(out_file, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
        for root, dirs, files in os.walk(ROOT):
            dirs[:] = [d for d in sorted(dirs) if not d.startswith(".") and d not in IGNORED_DIRS]
            is_root = Path(root) == ROOT
            for fname in sorted(files):
                if fname.startswith("."):
                    continue
                if is_root and fname in IGNORED_ROOT_FILES:
                    continue
                full = Path(root) / fname
                arcname = full.relative_to(ROOT).as_posix()
                if arcname == "manifest.json":
                    zf.writestr(arcname, manifest_bytes)
                else:
                    zf.write(full, arcname)
                count += 1
                print(f"[oix]   + {arcname}", flush=True)

    print(
        f"[oix] Packed {ext_id} ({count} files, {out_file.stat().st_size:,} bytes) -> {out_file.relative_to(ROOT)}",
        flush=True,
    )
    return out_file


def main() -> None:
    parser = argparse.ArgumentParser(description="Build & package obox Rust file-search .oix extension")
    parser.add_argument("--target", default=None, help="Platform target (e.g. win32-x64, win32-arm64, darwin-arm64, linux-x64)")
    parser.add_argument("--rust-target", default=None, help="Cargo target triple (e.g. x86_64-pc-windows-msvc)")
    parser.add_argument("--skip-compile", action="store_true", help="Skip cargo build and pack existing binaries")
    args = parser.parse_args()

    target = normalize_target(args.target or detect_host_target())
    if not args.skip_compile:
        compile_rust(target, args.rust_target)
    pack_oix(target)


if __name__ == "__main__":
    main()
