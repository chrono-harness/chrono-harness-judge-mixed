//! Admission of the actual version, classification, and document-path outputs of the release binary.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn accepts(version: bool, mixed: Option<bool>, rules_empty: bool, products_empty: bool,
    doc_fields: usize, base_empty: bool, candidate_empty: bool) -> (ok: bool)
    ensures ok == (version && mixed == Some(false) && rules_empty && products_empty
        && doc_fields == 2 && base_empty && candidate_empty),
{
    version && matches!(mixed, Some(false)) && rules_empty && products_empty
        && doc_fields == 2 && base_empty && candidate_empty
}
}

#[cfg(not(verus_keep_ghost))]
fn empty_array(value: &serde_json::Value) -> bool {
    value.as_array().is_some_and(Vec::is_empty)
}

#[cfg(not(verus_keep_ghost))]
fn admitted(
    expected: &str,
    stdout: &[u8],
    classification: &serde_json::Value,
    documents: &serde_json::Value,
) -> bool {
    // grep -Fx accepted a complete version line anywhere in stdout, including an unterminated last line.
    let version = stdout
        .split(|b| *b == b'\n')
        .any(|line| line == expected.as_bytes());
    let Some(fields) = documents.as_object() else {
        return false;
    };
    accepts(
        version,
        classification["mixed"].as_bool(),
        empty_array(&classification["rule_paths"]),
        empty_array(&classification["product_paths"]),
        fields.len(),
        empty_array(&documents["base"]),
        empty_array(&documents["candidate"]),
    )
}

#[cfg(not(verus_keep_ghost))]
fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args == ["--build"] {
        return release_build::build().map_err(|e| e.to_string());
    }
    observe(&args)
}

#[cfg(not(verus_keep_ghost))]
fn observe(args: &[String]) -> Result<(), String> {
    use std::fs;
    let [expected, version, classification, documents] = args else {
        return Err("usage: release_observation EXPECTED_VERSION VERSION_STDOUT CLASSIFICATION_STDOUT DOCUMENT_STDOUT".into());
    };
    let bytes = |path: &str| fs::read(path).map_err(|err| err.to_string());
    let json = |path: &str| serde_json::from_slice(&bytes(path)?).map_err(|err| err.to_string());
    if !admitted(
        expected,
        &bytes(version)?,
        &json(classification)?,
        &json(documents)?,
    ) {
        return Err("unexpected judge-mixed release output".into());
    }
    Ok(())
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn actual_fields_and_version_lines_determine_release_acceptance() {
    use serde_json::json;
    let class = json!({"mixed":false,"rule_paths":[],"product_paths":[],"other":"allowed"});
    let docs = json!({"base":[],"candidate":[]});
    assert!(admitted("v", b"prefix\nv\nsuffix", &class, &docs));
    assert!(admitted("v", b"v", &class, &docs));
    assert!(!admitted("v", b"xv", &class, &docs));
    assert!(!admitted("v", b"v\r\n", &class, &docs));
    for (key, bad) in [
        ("mixed", json!(true)),
        ("mixed", json!(null)),
        ("rule_paths", json!({})),
        ("product_paths", json!(["x"])),
    ] {
        let mut wrong = class.clone();
        wrong[key] = bad;
        assert!(!admitted("v", b"v", &wrong, &docs));
    }
    for wrong in [
        json!({"base":[]}),
        json!({"base":[],"candidate":["x"]}),
        json!({"base":{},"candidate":[]}),
        json!({"base":[],"candidate":[],"other":[]}),
    ] {
        assert!(!admitted("v", b"v", &class, &wrong));
    }
}

#[cfg(not(verus_keep_ghost))]
mod release_build {
    use std::{
        env, fs,
        io::Write,
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;
    fn exercise(binary: &Path, temp: &Path, tag: &str, run: &mut Run<'_>) -> Result<()> {
        let mut cmd = Command::new(binary);
        cmd.arg("--version");
        cmd.env("PATH", "");
        let (code, stdout, stderr) = run(&mut cmd, b"")?;
        fs::write(temp.join("version"), stdout)?;
        std::io::stderr().write_all(&stderr)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        let mut cmd = Command::new(binary);
        cmd.arg("classify-v1");
        cmd.env("PATH", "");
        let (code,stdout,stderr)=run(&mut cmd,b"{\"base\":{\"workflow\":\"w\",\"surfaces\":{},\"semantic_fields\":[]},\"candidate\":{\"workflow\":\"w\",\"surfaces\":{},\"semantic_fields\":[]},\"delta\":[],\"before\":{},\"after\":{}}\n")?;
        fs::write(temp.join("classification"), stdout)?;
        std::io::stderr().write_all(&stderr)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        let mut cmd = Command::new(binary);
        cmd.arg("document-paths-v1");
        cmd.env("PATH", "");
        let (code, stdout, stderr) =
            run(&mut cmd, b"{\"base\":[],\"candidate\":[],\"delta\":[]}\n")?;
        fs::write(temp.join("documents"), stdout)?;
        std::io::stderr().write_all(&stderr)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        let core = tag
            .strip_prefix('v')
            .unwrap_or(tag)
            .split('-')
            .next()
            .unwrap();
        let path = |file: &str| {
            temp.join(file)
                .into_os_string()
                .into_string()
                .map_err(|_| "release path must be UTF-8")
        };
        super::observe(&[
            format!("chrono-judge-mixed {core}"),
            path("version")?,
            path("classification")?,
            path("documents")?,
        ])?;
        Ok(())
    }

    pub(super) fn build() -> Result<()> {
        let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
        let root = PathBuf::from(env::var("CARGO_TARGET_DIR")?).join("release");
        let binary = root.join("chrono-judge-mixed");
        exercise(
            &binary,
            &temp,
            &env::var("GITHUB_REF_NAME")?,
            &mut |cmd, input| {
                let mut child = cmd
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()?;
                let write = child.stdin.take().unwrap().write_all(input);
                let out = child.wait_with_output()?;
                write?;
                Ok((
                    out.status.code().ok_or("child terminated by signal")?,
                    out.stdout,
                    out.stderr,
                ))
            },
        )?;
        let dist = temp.join("dist");
        fs::create_dir(&dist)?;
        let platform = env::var("PLATFORM")?;
        fs::copy(binary, dist.join(format!("chrono-judge-mixed-{platform}")))?;

        Ok(())
    }

    #[test]
    fn release_calls_use_the_actual_sample_and_check_outputs() -> Result<()> {
        let root = env::temp_dir().join(format!("judge-mixed-release-{}", std::process::id()));
        let temp = root.as_path();
        fs::create_dir(temp)?;
        let binary = Path::new("/release/program");
        let mut calls = 0;
        let mut mock = |cmd: &mut Command, input: &[u8]| -> Result<_> {
            calls += 1;
            assert_eq!(cmd.get_program(), binary);
            assert_eq!(
                cmd.get_envs().next().unwrap(),
                ("PATH".as_ref(), Some("".as_ref()))
            );
            match calls {
                1 => {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--version"]);
                    assert_eq!(input, b"");
                    Ok((0, b"chrono-judge-mixed 1.2.3\n".to_vec(), b"".to_vec()))
                }
                2 => {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["classify-v1"]);
                    let request: serde_json::Value = serde_json::from_slice(input)?;
                    assert_eq!(
                        request["base"],
                        serde_json::json!({"workflow":"w","surfaces":{},"semantic_fields":[]})
                    );
                    Ok((
                        0,
                        b"{\"mixed\":false,\"rule_paths\":[],\"product_paths\":[]}".to_vec(),
                        b"".to_vec(),
                    ))
                }
                3 => {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["document-paths-v1"]);
                    let request: serde_json::Value = serde_json::from_slice(input)?;
                    assert_eq!(request["base"], serde_json::json!([]));
                    Ok((0, b"{\"base\":[],\"candidate\":[]}".to_vec(), b"".to_vec()))
                }
                _ => panic!("unexpected release process"),
            }
        };
        exercise(binary, temp, "v1.2.3-rc.1", &mut mock)?;
        assert_eq!(calls, 3);
        let mut failed = 0;
        let result = exercise(binary, temp, "v1.2.3-rc.1", &mut |_, _| {
            failed += 1;
            Ok((7, Vec::new(), Vec::new()))
        });
        assert!(result.is_err());
        assert_eq!(failed, 1);
        fs::remove_dir_all(temp)?;
        Ok(())
    }
}
