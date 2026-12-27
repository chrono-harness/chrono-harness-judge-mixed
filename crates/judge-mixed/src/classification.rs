//! The FILEMAP and workflow projections describe both endpoints of the change.
//! Explicit inputs to the classification used by the FILEMAP workflow selector.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{
    ClassifiedPath, Delta, PathSurfaces, Pattern, Rule, RuleChange, document_entry, document_pair,
    documents_available, endpoints, fields_for_path, product_label, rule_label, surface_row,
    valid_modes, valid_surfaces, validate_endpoint, visited_patterns,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_classification::{
    ClassifiedPath, Delta, PathSurfaces, Pattern, Rule, RuleChange, document_pair,
    documents_available, endpoints, fields_for_path, surface_row, validate_endpoint,
};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::string::StringExecFns;

verus! {
/// Both consumers report the first invalid endpoint in baseline, candidate order.
pub fn validate_endpoints(base: &BTreeMap<String, String>, base_rules: &[Rule],
    candidate: &BTreeMap<String, String>, candidate_rules: &[Rule]) -> (out: Result<(), &'static str>)
    requires vstd::std_specs::btree::btree_map_wf(base), vstd::std_specs::btree::btree_map_wf(candidate), vstd::laws_cmp::obeys_cmp::<String>(),
    ensures
        out.is_ok() == (valid_surfaces(base@) && valid_modes(base_rules@)
            && valid_surfaces(candidate@) && valid_modes(candidate_rules@)),
        out matches Err(e) ==> e@ == (
            if !valid_surfaces(base@) { "E_SURFACE_REFERENCE: unknown surface"@ }
            else if !valid_modes(base_rules@) { "E_SEMANTIC_INPUT: unknown semantic change mode"@ }
            else if !valid_surfaces(candidate@) { "E_SURFACE_REFERENCE: unknown surface"@ }
            else { "E_SEMANTIC_INPUT: unknown semantic change mode"@ }),
{
    validate_endpoint(base, base_rules)?;
    validate_endpoint(candidate, candidate_rules)
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Endpoint {
    pub(crate) workflow: String,
    pub(crate) surfaces: BTreeMap<String, String>,
    pub(crate) semantic_fields: Vec<Rule>,
}

pub(crate) enum PathFailure<E> {
    Unregistered,
    MissingDocument,
    Semantic(E),
}

pub(crate) fn path_error(error: PathFailure<String>, path: &str) -> (reason: String)
    ensures match error {
        PathFailure::Unregistered => reason@ == "E_SURFACE_REFERENCE: no registration for "@ + path@,
        PathFailure::MissingDocument => reason@ == "E_SEMANTIC_INPUT: missing named document "@ + path@,
        PathFailure::Semantic(e) => reason == e,
    },
{
    match error {
        PathFailure::Semantic(e) => e,
        PathFailure::Unregistered => {
            let mut text = String::from_str("E_SURFACE_REFERENCE: no registration for ");
            text.append(path);
            text
        },
        PathFailure::MissingDocument => {
            let mut text = String::from_str("E_SEMANTIC_INPUT: missing named document ");
            text.append(path);
            text
        },
    }
}

pub open spec fn rule_surface(surface: Option<&String>) -> bool {
    surface matches Some(value) && rule_label(value@)
}

pub open spec fn product_surface(surface: Option<&String>) -> bool {
    surface matches Some(value) && product_label(value@)
}

/// The DELTA row fixes all lookups, including which endpoint identifies this
/// path as its workflow. A missing registration precedes all semantic work.
pub(crate) fn classify_path<'a, 'd, V: 'd, T, E, F>(
    base: &'a Endpoint, candidate: &'a Endpoint, delta: &'a Delta,
    before: &'d BTreeMap<String, V>, after: &'d BTreeMap<String, V>,
    patterns: &[Pattern], visit: F,
) -> (out: Result<ClassifiedPath<'a, RuleChange<'a, T>, PathSurfaces<'a>>, PathFailure<E>>)
    where F: Fn(Option<&'d V>, Option<&'d V>, &String, &String, bool, bool) -> Result<Vec<T>, PathFailure<E>>,
    requires
        vstd::std_specs::btree::btree_map_inv(&base.surfaces), vstd::std_specs::btree::btree_map_inv(&candidate.surfaces),
        vstd::std_specs::btree::btree_map_inv(before), vstd::std_specs::btree::btree_map_inv(after),
        vstd::laws_cmp::obeys_cmp::<String>(),
        forall|a: Option<&'d V>, b: Option<&'d V>, p: &String, m: &String, x: bool, y: bool|
            visit.requires((a, b, p, m, x, y)),
        forall|a: Option<&'d V>, b: Option<&'d V>, p: &String, m: &String, x: bool, y: bool, err: PathFailure<E>|
            visit.ensures((a, b, p, m, x, y), Err::<Vec<T>, PathFailure<E>>(err))
                ==> err is Semantic,
    ensures
        (out matches Err(PathFailure::Unregistered)) ==
            (document_entry(&base.surfaces, &delta.path).is_none()
                && document_entry(&candidate.surfaces, &delta.path).is_none()),
        out matches Ok(row) ==> {
            let old = document_entry(&base.surfaces, &delta.path);
            let new = document_entry(&candidate.surfaces, &delta.path);
            let whole = rule_surface(old) || rule_surface(new);
            row.path == &delta.path
                && row.product.is_some() == (product_surface(old) || product_surface(new))
                && (row.product matches Some(p) ==> p.path == &delta.path
                    && p.before_surface == old && p.after_surface == new)
                && (whole ==> row.rule.is_some())
                && (row.rule matches Some(r) ==> r.surfaces.path == &delta.path
                    && r.surfaces.before_surface == old && r.surfaces.after_surface == new
                    && r.whole_file == whole
                    && (whole || r.semantic.len() > 0))
        },
        (out matches Err(PathFailure::MissingDocument)) ==> {
            (delta.old_blob.is_some() && document_entry(before, &delta.path).is_none()
                || delta.new_blob.is_some() && document_entry(after, &delta.path).is_none())
                && exists|i: int| 0 <= i < patterns.len() && #[trigger] patterns@[i].0@ == delta.path@
        },
        out matches Err(PathFailure::Semantic(error)) ==> {
            let a = document_entry(before, &delta.path);
            let b = document_entry(after, &delta.path);
            let old_workflow = base.workflow@ == delta.path@;
            let new_workflow = candidate.workflow@ == delta.path@;
            (delta.old_blob.is_none() || a.is_some()) && (delta.new_blob.is_none() || b.is_some())
                && exists|i: int| 0 <= i < patterns.len() && patterns@[i].0@ == delta.path@
                    && #[trigger] visit.ensures((a, b, &patterns@[i].1, &patterns@[i].2,
                        old_workflow, new_workflow), Err::<Vec<T>, PathFailure<E>>(PathFailure::Semantic(error)))
        },
{
    let path = &delta.path;
    let (old, new) = document_pair(&base.surfaces, &candidate.surfaces, path);
    let previous = match old { Some(value) => Some(value.as_str()), None => None };
    let current = match new { Some(value) => Some(value.as_str()), None => None };
    let Some(surfaces) = endpoints(previous, current) else {
        return Err(PathFailure::Unregistered);
    };
    let (a, b) = document_pair(before, after, path);
    let old_workflow = base.workflow.as_str() == path.as_str();
    let new_workflow = candidate.workflow.as_str() == path.as_str();
    let available = documents_available(
        delta.old_blob.is_some(), a.is_some(), delta.new_blob.is_some(), b.is_some(),
    );
    let missing = |_path: &String| -> (failure: PathFailure<E>) ensures failure is MissingDocument
    { PathFailure::MissingDocument };
    let ghost missing_contract = missing;
    let result = fields_for_path(
        patterns, path, a, b, old_workflow, new_workflow, available, visit, missing,
    );
    proof {
        assert(old == document_entry(&base.surfaces, path));
        assert(new == document_entry(&candidate.surfaces, path));
        assert(old.is_some() || new.is_some());
        assert(old_workflow == (base.workflow@ == path@));
        assert(new_workflow == (candidate.workflow@ == path@));
        assert(available == ((delta.old_blob.is_none() || a.is_some())
            && (delta.new_blob.is_none() || b.is_some())));
        assert(a == document_entry(before, path));
        assert(b == document_entry(after, path));
        assert(surfaces.whole_rule == (rule_surface(old) || rule_surface(new)));
        assert(surfaces.product == (product_surface(old) || product_surface(new)));
    }
    let fields = match result {
        Ok(fields) => fields,
        Err(failure) => {
            let ghost observed = failure;
            proof {
                let (i, batches) = choose|i: int, batches: Seq<Vec<T>>|
                    0 <= i < patterns.len() && patterns@[i].0@ == path@
                    && #[trigger] visited_patterns(
                        patterns@, i, path, a, b, old_workflow, new_workflow, available, visit, batches,
                    )
                    && if available {
                        visit.ensures((a, b, &patterns@[i].1, &patterns@[i].2,
                            old_workflow, new_workflow), Err::<Vec<T>, PathFailure<E>>(failure))
                    } else { missing_contract.ensures((path,), failure) };
                assert(visited_patterns(patterns@, i, path, a, b,
                    old_workflow, new_workflow, available, visit, batches));
                if available {
                    assert(visit.ensures((a, b, &patterns@[i].1, &patterns@[i].2,
                        old_workflow, new_workflow), Err::<Vec<T>, PathFailure<E>>(failure)));
                    assert(failure is Semantic);
                } else {
                    assert(missing_contract.ensures((path,), failure));
                    assert(failure is MissingDocument);
                }
                assert(exists|j: int| 0 <= j < patterns.len() && #[trigger] patterns@[j].0@ == delta.path@) by {
                    assert(patterns@[i].0@ == delta.path@);
                }
                if let PathFailure::Semantic(error) = observed {
                    assert(exists|j: int| 0 <= j < patterns.len() && patterns@[j].0@ == delta.path@
                        && #[trigger] visit.ensures((a, b, &patterns@[j].1, &patterns@[j].2,
                            old_workflow, new_workflow), Err::<Vec<T>, PathFailure<E>>(PathFailure::Semantic(error)))) by {
                        assert(visit.ensures((a, b, &patterns@[i].1, &patterns@[i].2,
                            old_workflow, new_workflow), Err::<Vec<T>, PathFailure<E>>(failure)));
                    }
                }
            }
            return Err(failure);
        }
    };
    Ok(surface_row(path, old, new, surfaces, fields))
}
}

#[cfg(not(verus_keep_ghost))]
use super::{Documents, classify_endpoints};
#[cfg(not(verus_keep_ghost))]
use crate::verified_classification::required_paths;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::io::Read;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    base: Endpoint,
    candidate: Endpoint,
    delta: Vec<Delta>,
    before: Documents,
    after: Documents,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DocumentSelection {
    base: Vec<Rule>,
    candidate: Vec<Rule>,
    delta: Vec<Delta>,
}

/// Only a checked stream or a verified transfer can create an admitted input.
#[cfg(not(verus_keep_ghost))]
pub struct Input(Result<Vec<u8>, String>);

#[cfg(not(verus_keep_ghost))]
impl<R: Read> From<R> for Input {
    // verus-boundary 5ccc7128da19abd66bdb0413b910f10267d8c2f4f7e6044f6f2a683325eb11e9 Give decode_input the original stream with one extra byte to detect truncation.
    fn from(input: R) -> Self {
        Self(crate::verified_classification::decode_input(
            || {
                let mut bytes = Vec::new();
                input
                    .take(crate::verified_classification::INPUT_LIMIT as u64 + 1)
                    .read_to_end(&mut bytes)
                    .map_err(|e| e.to_string())?;
                Ok(bytes)
            },
            Ok,
            || "E_SEMANTIC_INPUT: input exceeds 64 MiB".to_owned(),
        ))
    }
}

#[cfg(not(verus_keep_ghost))]
impl Input {
    // verus-boundary 1f6a3f9f794ba9868448c2b8bc4a45d6022ff640267db1d52aef716eed12841a Let the operation-bound receiver validate the original length, identity and digest before decoding.
    pub fn negotiated(rx: &chrono_bulk::Receiver, input: impl Read) -> Self {
        Self(rx.read(input))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f9b317f133fbc6bade8435d6130e6cce72916f56ae6d728657fdca4a569c5965 Pass only admitted bytes to serde_json and preserve the original read error.
pub(crate) fn read<T: serde::de::DeserializeOwned>(input: impl Into<Input>) -> Result<T, String> {
    crate::on_success(input.into().0, |bytes| {
        serde_json::from_slice(&bytes).map_err(|e| format!("E_SEMANTIC_INPUT: {e}"))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b14ad71320b160e2c6f680ef3ededfe298b1b2199e24388d1edf64856fbe46af Deserialize DocumentSelection and serialize the required_paths result with serde_json.
pub fn document_paths(input: impl Into<Input>) -> Result<Value, String> {
    let request: DocumentSelection = read(input)?;
    let paths = required_paths(&request.base, &request.candidate, &request.delta);
    serde_json::to_value(paths).map_err(|e| e.to_string())
}

/// Evaluate caller-provided endpoint data without inspecting the filesystem.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 65a7681825c39abb29980ad67c3896c8622d41dc7ebaa3addb6fe166f7379dc8 Decode caller JSON and encode classification rows. validate_endpoints checks both inputs before classification.
pub fn query(input: impl Into<Input>) -> Result<Value, String> {
    let q: Query = read(input)?;
    validate_endpoints(
        &q.base.surfaces,
        &q.base.semantic_fields,
        &q.candidate.surfaces,
        &q.candidate.semantic_fields,
    )?;
    serde_json::to_value(classify_endpoints(
        &q.base,
        &q.candidate,
        &q.delta,
        &q.before,
        &q.after,
    )?)
    .map_err(|e| e.to_string())
}
