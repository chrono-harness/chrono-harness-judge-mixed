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

At the start of a task run `mise run harness-setup` to install selected tools and refresh the root guide. After success reread [AGENTS.md](../AGENTS.md), the alias for CLAUDE.md. If installation fails, check platform support, the download diagnostic and the pinned checksum. A failed rule download preserves the existing instructions. Restore connectivity and repeat setup.

The default `pinned` policy uses the [mise recipe](../.config/mise/conf.d/chrono-harness.toml). In [template answers](template-answers.yml), `tool_versions` selects stable, preview or an exact tag per tool. To temporarily install each selected organization tool's latest preview, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. Substitute `stable` or an exact `v` tag as needed. Run ordinary setup to restore repository choices. [CI installation](ci/install.sh) uses registered check tools. Branches, tags and detached HEAD follow the same rules.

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
