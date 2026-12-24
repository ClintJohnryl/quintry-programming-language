//! Embeds `assets/quintry.ico` into the Windows `quintry` executable.
//!
//! The resource compiler (`rc.exe`, shipped with the Windows SDK) compiles a
//! one-line `.rc` file into a `.res` that is passed to the linker. If `rc.exe`
//! is unavailable the build still succeeds, just without a custom icon.

use std::path::{Path, PathBuf};
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=../../assets/quintry.ico");
    println!("cargo:rerun-if-env-changed=RC");
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("windows") {
        return;
    }

    let manifest_dir = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_default());
    let icon = manifest_dir.join("../../assets/quintry.ico");
    if !icon.is_file() {
        println!("cargo:warning=quintry.ico not found; building without an icon");
        return;
    }
    let Some(rc) = find_rc() else {
        println!("cargo:warning=rc.exe not found; building quintry.exe without an icon");
        return;
    };

    let out_dir = PathBuf::from(std::env::var("OUT_DIR").unwrap_or_default());
    let rc_file = out_dir.join("quintry.rc");
    let resource = out_dir.join("quintry.res");
    // Forward slashes: backslashes are escape introducers in .rc strings
    // (a path containing `\Temp` would otherwise embed a tab character).
    let content = format!(
        "1 ICON \"{}\"\n",
        icon.display().to_string().replace('\\', "/")
    );
    if std::fs::write(&rc_file, content).is_err() {
        println!("cargo:warning=cannot write the icon resource script");
        return;
    }
    match Command::new(&rc)
        .args([
            "/nologo",
            "/fo",
            &resource.to_string_lossy(),
            &rc_file.to_string_lossy(),
        ])
        .status()
    {
        Ok(status) if status.success() => {
            println!("cargo:rustc-link-arg-bins={}", resource.display());
        }
        _ => println!("cargo:warning=rc.exe failed; building quintry.exe without an icon"),
    }
}

/// Finds `rc.exe`: `$RC`, then `PATH`, then the Windows Kits layout.
fn find_rc() -> Option<PathBuf> {
    if let Ok(rc) = std::env::var("RC") {
        let candidate = PathBuf::from(rc);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    if let Ok(paths) = std::env::var("PATH") {
        for directory in std::env::split_paths(&paths) {
            let candidate = directory.join("rc.exe");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    let kits = Path::new(r"C:\Program Files (x86)\Windows Kits\10\bin");
    if let Ok(entries) = std::fs::read_dir(kits) {
        for entry in entries.flatten() {
            let candidate = entry.path().join("x64").join("rc.exe");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    None
}
