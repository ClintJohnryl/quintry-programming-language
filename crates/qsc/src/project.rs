//! Minimal `quintry.toml` project manifest.
//!
//! Supported subset of TOML (deliberately small, no dependency):
//!
//! ```toml
//! [project]
//! name = "hello"
//! version = "1.0.0"   # optional, defaults to 1.0.0
//! entry = "src/main.q"
//! ```
//!
//! - `#` starts a comment; blank lines are ignored.
//! - Only the `[project]` section and the three keys above are accepted;
//!   unknown sections, keys or duplicates are errors (predictability over
//!   permissiveness).
//! - Values are double-quoted strings with `\\`, `\"`, `\n` and `\t` escapes.
//! - `entry` must be a relative path inside the project (no `..`, no root).

use std::path::{Component, Path};

/// A parsed project manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectConfig {
    pub name: String,
    pub version: String,
    /// Source file of the program, relative to the project root.
    pub entry: String,
}

impl ProjectConfig {
    pub const DEFAULT_VERSION: &'static str = "1.0.0";

    /// Reads and parses `path`.
    pub fn load(path: &Path) -> Result<Self, String> {
        let source = std::fs::read_to_string(path)
            .map_err(|error| format!("cannot read `{}`: {error}", path.display()))?;
        Self::parse(&source).map_err(|error| format!("invalid `{}`: {error}", path.display()))
    }

    /// Parses manifest text.
    pub fn parse(source: &str) -> Result<Self, String> {
        let mut section = String::new();
        let mut name: Option<String> = None;
        let mut version: Option<String> = None;
        let mut entry: Option<String> = None;

        for (index, raw) in source.lines().enumerate() {
            let line_number = index + 1;
            let line = raw.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            if line.starts_with('[') {
                let Some(inner) = line.strip_prefix('[').and_then(|l| l.strip_suffix(']')) else {
                    return Err(format!("line {line_number}: expected `]`"));
                };
                section = inner.trim().to_string();
                if section != "project" {
                    return Err(format!("line {line_number}: unknown section `[{section}]`"));
                }
                continue;
            }
            let Some((key, value)) = line.split_once('=') else {
                return Err(format!("line {line_number}: expected `key = \"value\"`"));
            };
            let key = key.trim();
            let value = parse_string(value.trim())
                .map_err(|message| format!("line {line_number}: {message}"))?;
            if section != "project" {
                return Err(format!(
                    "line {line_number}: key `{key}` outside `[project]`"
                ));
            }
            let slot = match key {
                "name" => &mut name,
                "version" => &mut version,
                "entry" => &mut entry,
                other => {
                    return Err(format!("line {line_number}: unknown project key `{other}`"));
                }
            };
            if slot.is_some() {
                return Err(format!("line {line_number}: duplicate key `{key}`"));
            }
            *slot = Some(value);
        }

        let name = name.ok_or("missing `name` in `[project]`")?;
        let entry = entry.ok_or("missing `entry` in `[project]`")?;
        validate_entry(&entry)?;
        Ok(ProjectConfig {
            name,
            version: version.unwrap_or_else(|| Self::DEFAULT_VERSION.to_string()),
            entry,
        })
    }
}

/// `entry` must stay inside the project root and be relative.
fn validate_entry(entry: &str) -> Result<(), String> {
    let path = Path::new(entry);
    if entry.is_empty() {
        return Err("`entry` must not be empty".to_string());
    }
    if path.is_absolute() {
        return Err("`entry` must be relative to the project root".to_string());
    }
    for component in path.components() {
        match component {
            Component::ParentDir => {
                return Err("`entry` must not contain `..`".to_string());
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err("`entry` must be relative to the project root".to_string());
            }
            _ => {}
        }
    }
    Ok(())
}

fn parse_string(value: &str) -> Result<String, String> {
    let Some(inner) = value.strip_prefix('"').and_then(|v| v.strip_suffix('"')) else {
        return Err(format!("expected a quoted string, found `{value}`"));
    };
    let mut result = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            result.push(c);
            continue;
        }
        match chars.next() {
            Some('\\') => result.push('\\'),
            Some('"') => result.push('"'),
            Some('n') => result.push('\n'),
            Some('t') => result.push('\t'),
            Some(other) => return Err(format!("unsupported escape `\\{other}`")),
            None => return Err("trailing `\\` in string".to_string()),
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_a_minimal_manifest() {
        let config = ProjectConfig::parse(
            "[project]\nname = \"hello\"\nversion = \"1.2.3\"\nentry = \"src/main.q\"\n",
        )
        .unwrap();
        assert_eq!(config.name, "hello");
        assert_eq!(config.version, "1.2.3");
        assert_eq!(config.entry, "src/main.q");
    }

    #[test]
    fn version_defaults_and_comments_are_ignored() {
        let config = ProjectConfig::parse(
            "# a project\n[project]\nname = \"hello\" # inline\nentry = \"main.q\"\n",
        )
        .unwrap();
        assert_eq!(config.version, ProjectConfig::DEFAULT_VERSION);
    }

    #[test]
    fn duplicate_and_unknown_keys_are_errors() {
        assert!(
            ProjectConfig::parse("[project]\nname = \"a\"\nname = \"b\"\nentry = \"m.q\"")
                .unwrap_err()
                .contains("duplicate")
        );
        assert!(
            ProjectConfig::parse("[project]\nname = \"a\"\nentry = \"m.q\"\nextra = \"x\"")
                .unwrap_err()
                .contains("unknown project key")
        );
        assert!(
            ProjectConfig::parse("[other]\nname = \"a\"")
                .unwrap_err()
                .contains("unknown section")
        );
    }

    #[test]
    fn missing_required_keys_are_errors() {
        assert!(
            ProjectConfig::parse("[project]\nentry = \"m.q\"")
                .unwrap_err()
                .contains("name")
        );
        assert!(
            ProjectConfig::parse("[project]\nname = \"a\"")
                .unwrap_err()
                .contains("entry")
        );
    }

    #[test]
    fn malformed_lines_are_errors() {
        assert!(
            ProjectConfig::parse("[project]\nname = hello\nentry = \"m.q\"")
                .unwrap_err()
                .contains("quoted string")
        );
        assert!(
            ProjectConfig::parse("[project]\nname \"a\"")
                .unwrap_err()
                .contains("key = ")
        );
        assert!(
            ProjectConfig::parse("[project]\nname = \"a\\z\"\nentry = \"m.q\"")
                .unwrap_err()
                .contains("escape")
        );
    }

    #[test]
    fn entry_must_stay_inside_the_project() {
        for entry in ["/abs/main.q", "../main.q", "src/../../main.q"] {
            let source = format!("[project]\nname = \"a\"\nentry = \"{entry}\"");
            assert!(
                ProjectConfig::parse(&source).is_err(),
                "`{entry}` must be rejected"
            );
        }
        assert!(ProjectConfig::parse("[project]\nname = \"a\"\nentry = \"src/main.q\"").is_ok());
    }
}
