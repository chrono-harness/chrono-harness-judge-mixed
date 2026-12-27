# chrono-harness-judge-mixed

[简体中文](README.zh-CN.md) · [Setup and checks](.chrono-harness/USAGE.md) · [Specification](spec/catalog.json)

Mixed identifies changes that affect both policy and product.

## Decide what needs review

Follow [setup](.chrono-harness/USAGE.md) and run `mise exec -- ./check.sh` in your task worktree. Aggregation reads this run's originals. Successful verification releases Verus libraries and dep-info immediately.

Adding a source file and its ordinary FILEMAP row is membership. The affected tests still run. Changing a registered policy field alongside the product triggers `W_MIXED_JUDGE_PRODUCT`. Compare impact and costs at both revisions and check applicable integration requirements. A warning alone allows exit 0. Other findings retain their own severity and status.

## Query a classification

Both standalone commands read one JSON object from stdin (up to 64 MiB) and only require Mixed. A successful query writes JSON to stdout and exits 0. For invalid input, read the diagnostic on stderr and expect exit 2. For `E_USAGE`, remove extra command arguments and pipe the request through stdin.

1. To fetch semantic documents from Git, pass the `base` and `candidate` semantic field declarations and `delta` to `chrono-judge-mixed document-paths-v1`. The two matching path arrays list the required files that exist at each endpoint.
2. Read those documents at the fixed revisions. Send `base`, `candidate`, `delta`, `before` and `after` to `chrono-judge-mixed classify-v1`. Each endpoint includes the workflow path in `workflow`, the path map in `surfaces` and configured `semantic_fields`. The last two document maps supply JSON by path for the declared fields.
3. FILEMAP uses the returned rule paths, product paths and specific changes. This command shares the judge's classification logic.

## Transfer large queries

A caller can use the pinned [chrono-bulk library](https://github.com/chrono-harness/chrono-harness-runner/tree/6987f8bd72036b7e46fa0acec9380b03c667067d/crates/bulk) with `document-paths-v1`, `classify-v1`, `plan-classification-v1` and `report-v1`. Create one `Exchange` for the operation and exact input bytes, set `CHRONO_BULK_V1` with `configure` for that child alone and send `input` to stdin. After success, verify stdout with `finish`. On failure keep the original error and drop the exchange. Never replay a failed transfer.

Requests and responses choose independently. Below 64 MiB and within the pipe budget the original bytes stay inline. Otherwise the sender writes a private file and sends an 80-byte receipt. Both sides enforce the negotiated limit of at most 256 MiB and check the file identity, length and digest. An invalid transfer exits 2. Without an offer, stdin retains its 64 MiB inclusive limit. The preparation command passes its offer through to Registration at exec. Registration starts a separate exchange for the plan.

## Trace host evidence

With `--protocol chrono-judge/v1`, install `chrono-harness judge-pipeline` and `chrono-judge-registration classification-inputs-v1`. The runner checks the sealed request and process limits. Mixed validates FILEMAP and cost prerequisites and selects paths by semantic declaration. Registration interprets both registries, reads documents at the selected commits and includes bound Git observations in its response.

For a mismatched prerequisite, compare both commit IDs and the changed paths with the original impact and cost reports. Regenerate the affected prerequisites for the fixed pair before trusting classification. Check independent workflow errors such as `E_INTEGRATION_REQUIRED` even when the mixed warning appears.

## Keep evidence before cleanup

Use a task worktree for checks and move long-lived evidence out within 24 hours. From the primary checkout run `mise exec -- chrono-worktree maintain --host-root . --config .chrono-harness/worktree.json` for one maintenance cycle. The exclusive worker checks identity, leases and source preservation before reclaiming eligible artifacts.

In long-lived checkouts a worktree lease covers the standard check. Native builds use `.chrono-harness/native-check/`. Maintenance acquires an exclusive lease to reclaim registered temporary directories in batches, including interrupted Cargo output. Callers maintain external `CARGO_TARGET_DIR` locations. Identify owners and active uses of older `target/check.*` directories before archiving or removing them.

Full checks in the primary checkout write reports under `.chrono-harness/state/` in `preparation/` and `collection/`. Standalone unit reports go in `mixed/` under the same root. Transfer needed originals before the next cleanup batch. Registered reader leases protect active reports. Owners must check, archive and explicitly adopt reports that predate activation.

## Maintain the specification

Update behavior, acceptance criteria and dependencies in the implementation PR. Keep the [English catalog](spec/catalog.json) and [Chinese translation](spec/catalog.zh-CN.json) aligned by requirement ID. From the organization entry repository run `mise exec -- chrono-spec list judge-mixed` to browse the registered requirements. See the [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).
