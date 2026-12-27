# chrono-harness-judge-mixed

[English](README.md) · [安装与验证](.chrono-harness/USAGE.zh-CN.md) · [中文规范](spec/catalog.zh-CN.json)

识别规则和产品的混合变更。

## 判断变更范围

新增源码和对应的普通 FILEMAP 成员行属于入册，仍要运行受影响的测试。同时修改政策字段和产品时会出现 `W_MIXED_JUDGE_PRODUCT`。对照两端影响和成本，核对适用的集成要求。只有告警时退出 0，其他发现保留各自的严重性与状态。

按[安装步骤](.chrono-harness/USAGE.zh-CN.md)准备后，在任务工作树中运行 `mise exec -- ./check.sh`。检查汇总读取本轮原件，Verus 的编译库和 dep-info 在成功核验后立即释放。需要长期保存的报告请在 24 小时内转存到工作树之外。

## 清理前保留证据

在主检出运行 `mise exec -- chrono-worktree maintain --host-root . --config .chrono-harness/worktree.json` 可执行一轮工作树维护。独占执行者核对身份、租约与源码保全情况，然后回收符合条件的产物。

长期主检出的原生编译使用专属的 `.chrono-harness/native-check/`。整次标准检查持有工作树租约。同一项维护在取得排他租约后批量回收已登记的临时目录，包括检查中断后遗留的 Cargo 文件。需要跨期使用的报告应在下一次维护前转存。外置 `CARGO_TARGET_DIR` 由调用方维护。迁移前遗留的 `target/check.*` 需先确认所有者和使用情况，再转存或移除。

## 查询分类

遇到 `E_USAGE` 时去掉多余的参数，从标准输入送入一个 JSON 对象。

供 FILEMAP 使用的 `chrono-judge-mixed classify-v1` 从 stdin 读取 JSON。调用者给出 `base`、`candidate`、`delta`、`before` 和 `after`。两个端点分别包含工作流路径 `workflow`、本次各路径的 `surfaces` 映射及配置中的 `semantic_fields`。后两个对象按路径提供已声明语义字段所需的 JSON。调用者负责从固定端点取得这些数据。命令复用本仓判官的分类，成功向 stdout 返回规则路径、产品路径和具体变化，退出 0；输入无效时向 stderr 写出原因，退出 2。

需要从 Git 读取语义文档时，先向 `chrono-judge-mixed document-paths-v1` 提交 `base`、`candidate` 两组 semantic_fields 和 `delta`。返回的两个同名路径数组分别列出该端点存在且分类需要的文件。两个数据命令的 stdin 上限均为 64 MiB。

## 传输大查询

`document-paths-v1`、`classify-v1`、`plan-classification-v1` 和 `report-v1` 可使用固定版本的 [chrono-bulk 库](https://github.com/chrono-harness/chrono-harness-runner/tree/6987f8bd72036b7e46fa0acec9380b03c667067d/crates/bulk)。调用方用操作名和原始请求字节创建一次 `Exchange`，通过 `configure` 只给当前子进程设置 `CHRONO_BULK_V1`，将 `input` 写入 stdin。成功后用 `finish` 核验 stdout。失败时保留原错误，释放本次交换，不重放。

请求和响应分别选择通道。正文小于 64 MiB 且未超管道预算时直接收发。否则发送端写入私有文件，管道只传 80 字节回执。协商上限最多为 256 MiB，收件时校验文件身份、长度和摘要。传输无效时退出 2。未协商时 stdin 仍可读取最多 64 MiB。准备命令通过 exec 将协商信息原样交给 Registration，后者为计划查询新建一次交换。

## 核对宿主证据

前置报告不匹配时，对照两端提交及变更路径，在相同提交对上重建影响和成本报告。即使出现混合告警，也要处理 `E_INTEGRATION_REQUIRED` 等独立错误。

宿主调用原生 `--protocol chrono-judge/v1` 时，需要已安装的 `chrono-harness judge-pipeline` 和 `chrono-judge-registration classification-inputs-v1`。runner 核对封存请求和进程限额。mixed 核对 FILEMAP 和成本前置结果，按语义声明选择路径。registration 解释两端登记、读取所选提交中的文档，并在响应中保留绑定的 Git 读取记录。单独运行 `classify-v1` 和 `document-paths-v1` 只需 mixed 本身。

主检出的一次完整检查会产生 `.chrono-harness/state/preparation/` 和 `collection/` 中的报告。单独运行本仓单元时，报告写入 `mixed/`。三个目录位于同一个 `.chrono-harness/state/` 下，在上方维护轮次中回收。需要跨期使用的原件请在下一批次前转存；持有已登记读者租约时会保全。首次启用前已有的报告，由持有者核对、转存后显式接管。

## 维护规范

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list judge-mixed` 浏览本仓条款。[中文规范](spec/catalog.zh-CN.json) · [英文登记源](spec/catalog.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md)
