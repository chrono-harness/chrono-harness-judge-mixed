<a id="chrono-harness-judge-mixed-使用说明"></a>
# Working with chrono-harness-judge-mixed

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Project instructions](../CLAUDE.md) · [Chrono Harness](https://github.com/chrono-harness/chrono-harness-main)

Mixed identifies changes that affect both policy and product. Use `dev` for everyday development and PRs. Stable releases come from `main`.

## Set up a checkout

Run these commands from the repository root on first checkout.

```sh
mise trust
mise run harness-setup
```

At the start of a task run `mise run harness-setup` to install selected tools and refresh the root guide. After success reread [AGENTS.md](../AGENTS.md), the alias for CLAUDE.md. If installation fails, check platform support, the download diagnostic and the expected checksum. A failed rule download preserves the existing instructions. Restore connectivity and repeat setup.

Ordinary setup resolves the latest public stable release of each selected Chrono command on every run. The [installation request](installer/request.json) follows the [template answers](template-answers.yml). Use `tool_versions` for per-tool exceptions when rendering the request. For a temporary override run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`, substituting `stable` or an exact `v` tag as needed. Run ordinary setup again to restore repository choices.

mise reads versions and platform checksums from `.chrono-harness/state/tool-selection/versions.toml` and falls back to the [fixed recipe](../.config/mise/conf.d/chrono-harness.toml) for commands without a selection. [CI installation](ci/install.sh) uses [fixed Actions](ci/fixed-components/action.yml) updated through dependency PRs and the recipe for other tools, including Mixed. The native tests exercise the candidate binary via `CHRONO_TEST_MIXED`.

<a id="本仓验证"></a>
## Verify a change

From the repository root run `mise exec -- ./check.sh`. The Git change set selects classification proofs, independent boundary expectations and native behavior tests. See the [product](../crates/judge-mixed) and [native tests](../crates/judge-mixed-tests).

Without arguments the script installs registered tools and runs `chrono-harness check` with the caller's PATH. The check source defaults to `local`. With arguments it passes them to the registered Host Bootstrap seed for the [native check](ci/native-check.json).

On failure read the first diagnostic and check the base and candidate commits. Repair the registration or input and repeat the check. GitHub's `check` verifies unit results for the same fixed candidate. Use `mise exec -- chrono-pr pr-reminders` for local reminders. Query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`, replacing NUMBER and SHA with the PR number and full head commit.

## Change the template language

In a clean worktree select English or Simplified Chinese with the command below. Commit generated files with the answers.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## Local worktree maintenance

Run `mise run harness-setup` in the primary checkout to install or refresh this clone's two-hour maintenance service using the [pinned worker](maintenance-worker.toml). CI and linked checkouts skip installation. `CHRONO_WORKTREE_TIMER=off mise run harness-setup` skips this installation only. To stop an existing service, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` in the primary checkout.

After an upgrade, use `mise exec -- chrono-worktree status --host-root .` to review registrations and protection reasons. Existing registrations require explicit migration. Confirm the checkout's owner, pending work and [cleanup policy](cleanup.json) before running `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy` in the primary checkout for each registered absolute path. If migration fails, preserve the checkout and follow the receipt.

Previously, reuse and deletion depended on creation age (23 and 24 hours respectively). Both now require 24 continuous idle hours since first observation, last managed use and last write. Readers must hold a lease. Active or unknown usage, pending diagnostic handoffs and preservation failures protect the checkout. Maintenance keeps the original branch. Use `original_ref`, `index_ref` and `retained_ref` from the receipt's `source_preservation` to [restore and check the changes](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50) in a new directory.
