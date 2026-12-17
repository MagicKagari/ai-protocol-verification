# AI 能不能独立完成工业协议的形式化验证？

[![复验 NETCONF](https://github.com/MagicKagari/ai-protocol-verification/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/MagicKagari/ai-protocol-verification/actions/workflows/verify.yml)

[English](README.md) · [研究问题](#研究问题) · [相关研究（英文）](RELATED_WORK.md) · [NETCONF 案例](cases/netconf/README.md) · [研究方法](METHOD.md) · [实验记录模板](templates/run.md)

**本项目是持续研究中的原型。** 我们研究 AI 能否把自然语言标准忠实地转化为可由机器验证的模型。首个案例只涉及 [RFC 6241](https://www.rfc-editor.org/rfc/rfc6241.html) 中部分 NETCONF 操作，未覆盖整份 RFC，也不能据此认定某台服务器符合规范。

## AI 贡献与研究透明度

据项目发起人说明，GPT-6.3 Astra Max 通过 Codex 完成了绝大部分实现、形式化建模、证明开发、实验和文档工作。人类研究者发起了研究，提出原始目标，选定部分场景，并提供总体指导。

首个案例属于回顾性研究。现有记录不足以精确还原人工介入情况。**AI 在多大程度上进行了自主推理，仍是开放问题。**

## 研究问题

| 编号 | 问题 | NETCONF 基线提供的证据 |
|---|---|---|
| **RQ1** | AI 能否独立将自然语言协议标准转化为可编译、可执行的形式化模型？ | [模型](cases/netconf/Netconf/Model.lean)可以在 Lean 4.19.0 中构建和运行。回顾性记录不足以认定 AI 独立完成了建模。 |
| **RQ2** | 模型在多大程度上忠实表达了原规范的要求与歧义？ | [案例报告](cases/netconf/README.md)将部分条款对应到模型规则，并指出一项会改变结果的解释。仍需独立审阅。 |
| **RQ3** | AI 能否发现规范未明确保证的性质，并构造机器可验证的反例？ | Lean 已在一种候选配置刷新策略下验证了[可达反例](cases/netconf/Netconf/Witnesses.lean#L33)。规范是否允许这项策略仍需单独论证。 |
| **RQ4** | 完成这些任务究竟需要多少人工技术介入，分别发生在哪些阶段？ | 初始任务给出了目标性质和待查场景。现有记录不足以量化后续建模和证明中的人工帮助。 |

[相关研究](RELATED_WORK.md)对照了六项工作的输入材料、验证范围和人工介入环节。

## 一个能亲手复验的结果

客户端临时将配置从 0 改成 7。超时后服务器成功回滚到 0。如果无人再次编辑，下一次普通提交能让 7 重新生效吗？

在[基线模型](cases/netconf/Netconf/Model.lean#L31)中可以。在超时前锁住候选配置会保留草稿。以下两条执行轨迹只相差这一步。

| 执行轨迹 | 超时后的运行配置 | 超时后的候选配置 | 再次提交后的运行配置 |
|---|---:|---:|---:|
| [加锁](cases/netconf/evidence/traces.txt#L71) | 0 | 7 | **7** |
| [不加锁](cases/netconf/evidence/traces.txt#L80) | 0 | 0 | **0** |

Lean 验证了[反例的可达性](cases/netconf/Netconf/Witnesses.lean#L33)。[保持回滚值的充要条件](cases/netconf/Netconf/Witnesses.lean#L10)以超时后紧接着的一次普通提交成功为前提。具体服务器是否采用这种刷新规则，需要另行验证。

## 复验案例

安装 Python 3.10 或以上版本（CI 使用 3.14）和[包含 Lake 的 Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0)。使用 [elan](https://github.com/leanprover/elan) 时，它会按[工具链文件](cases/netconf/lean-toolchain)选择版本，首次运行可能需要下载。复验只使用 Python 标准库和 Lean 自带的库，无需凭据或其他仓库。在仓库根目录运行以下命令。

```sh
python verify.py
```

复验会核对 **22 个固定文件**，审计 **131 条具名定理**，重放含自动生成辅助项的 **555 条定理声明**，并比对 **26 组已记录的轨迹**。要对照前述两条轨迹，从根目录执行以下命令。

```sh
cd cases/netconf
lake exe netconf replay
lake exe netconf cleared
```

[CI 工作流](.github/workflows/verify.yml)仅在仓库公开时响应推送、拉取请求和手动触发，运行同一个复验脚本。跳过的任务不提供验证结果。

## 怎样获得更强的证据？

[研究方法](METHOD.md)分别评价**机械有效性**、**语义忠实度**和 **AI 的独立性**。后续实验计划事先固定任务，使用全新工作区，[记录](templates/run.md)可能接触过的已有解答、人工介入和失败尝试，再由独立审阅者对照原文检查模型与反例。

## 许可证与来源

本项目采用 [Apache License 2.0](LICENSE)。[案例来源说明](cases/netconf/README.md#provenance-and-third-party-materials)列出了私有源仓库的版本、收录的 22 个文件及外部参考资料。
