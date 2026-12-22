# chrono-harness-judge-mixed 使用说明

[English](USAGE.md) · [产品说明](../README.zh-CN.md) · [工作指南](../CLAUDE.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

识别规则和产品的混合变更。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。每次普通安装都为每个已选 Chrono 命令解析最新公开正式版。[安装请求](installer/request.json) 由[模板答案](template-answers.yml)生成，生成时可用 `tool_versions` 为单个工具指定例外。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 可改用最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。

mise 从 `.chrono-harness/state/tool-selection/versions.toml` 读取版本和平台摘要，缺少选择时读取[固定配方](../.config/mise/conf.d/chrono-harness.toml)。[CI 安装](ci/install.sh)使用通过依赖更新 PR 升级的[固定 Action](ci/fixed-components/action.yml)，其余工具（包括 Mixed）取自配方。原生测试通过 `CHRONO_TEST_MIXED` 运行候选二进制。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。完整规则和本仓开发步骤见根 [CLAUDE.md](../CLAUDE.md)。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 安装与检查故障

安装失败时先核对平台、下载错误和固定版本校验值。规则刷新失败会保留已有指令，恢复连接后重新运行安装命令。检查失败时核对首个诊断和两端提交，修正登记或输入后从仓库根目录重新检查。GitHub 的 `check` 还要核对同一候选的原始单元结果。

## 本仓验证

产品位于 [`crates/judge-mixed`](../crates/judge-mixed)。原生测试位于 [`crates/judge-mixed-tests`](../crates/judge-mixed-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 执行本仓的检查。 本仓按 Git 变更执行已登记的分类证明、独立边界预期和原生行为测试。GitHub 汇总核对同一固定候选的单元原件。

不带参数时，`./check.sh` 安装登记工具并运行 `chrono-harness check`。带参数时交给 Host Bootstrap，按 [原生配置](ci/native-check.json) 执行。

## 切换模板语言

要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

## 本地工作树维护

在主检出运行 `mise run harness-setup` 会按[发行固定值](maintenance-worker.toml)安装或刷新本克隆每两小时一次的维护。CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。要停用已有服务，在主检出运行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。

升级后用 `mise exec -- chrono-worktree status --host-root .` 查看登记与保护原因。旧登记不会自动改写。核对目标检出的归属、尚未交接的工作和[清理策略](cleanup.json)后，在主检出逐项运行 `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy`，其中 `path` 是已登记检出的绝对路径。若迁移被拒绝，保留现场并按回执处理。

原策略以创建后 23 小时和 24 小时分别判定复用与删除。现在两者都要求连续空闲 24 小时，首次观察、受管使用和最近写入均须满足窗口。只读访问需使用租约。仍在使用、身份未知、诊断未交接或保全失败的工作继续保留。维护不删除原分支。按回执 `source_preservation` 中的 `original_ref`、`index_ref` 和 `retained_ref` 在新目录[恢复并核对差异](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50)。
