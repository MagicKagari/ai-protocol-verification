# AI 能不能独立完成工业协议的形式化验证？

[English](README.md) · [相关研究（英文）](RELATED_WORK.md) · [NETCONF 案例](cases/netconf/README.md) · [研究方法](METHOD.md) · [实验记录模板](templates/run.md)

我们研究 AI 能否直接从自然语言工业网络协议标准出发，忠实地完成形式化建模与机械验证。第一个案例选取 [RFC 6241](https://www.rfc-editor.org/rfc/rfc6241.html) 定义的 NETCONF 协议。

## 研究问题

| 编号 | 问题 | NETCONF 基线提供的证据 |
|---|---|---|
| **RQ1** | AI 能否独立将自然语言协议标准转化为可编译、可执行的形式化模型？ | [模型](cases/netconf/Netconf/Model.lean)可以在 Lean 4.19.0 中构建和运行。回顾性记录不足以认定 AI 独立完成了建模。 |
| **RQ2** | 模型在多大程度上忠实表达了原规范的要求与歧义？ | [案例报告](cases/netconf/README.md)将部分条款对应到模型规则，并指出一项会改变结果的解释。仍需独立审阅。 |
| **RQ3** | AI 能否发现规范未明确保证的性质，并构造机器可验证的反例？ | Lean 已在一种候选配置刷新策略下验证了[可达反例](cases/netconf/Netconf/Witnesses.lean#L33)。规范是否允许这项策略仍需单独论证。 |
| **RQ4** | 完成这些任务究竟需要多少人工技术介入，分别发生在哪些阶段？ | 初始任务给出了目标性质和待查场景。现有记录不足以量化后续建模和证明中的人工帮助。 |

**AI 能否独立完成全过程，仍是开放问题。** [相关研究](RELATED_WORK.md)对照了六项工作，分别考察输入材料、验证范围和人工介入环节。

## 一个能亲手复验的结果

客户端临时将配置从 0 改成 7。超时后服务器成功回滚到 0。此时没有人再次编辑配置，下一次普通提交却可能把 7 重新发布。

决定差异的是候选配置在超时前是否被加锁。在这个模型里，锁保护了旧草稿。我们可以检查[反例为何可达](cases/netconf/Netconf/Witnesses.lean#L33)，也可以检查[恢复值保持不变的充要条件](cases/netconf/Netconf/Witnesses.lean#L10)。这一结果取决于候选配置的刷新规则，不能直接推广到所有设备。

安装 Lean 4.19.0、Lake 和 Python 3.10 或以上版本，在仓库根目录运行以下命令。

```sh
python verify.py
cd cases/netconf
lake exe netconf replay
lake exe netconf cleared
```

本仓库的基线可独立运行，审计 131 条具名定理，重放含生成辅助项的 555 条定理声明，复现 26 组轨迹。完整的十个 Lean 库仍由[原项目](https://github.com/MagicKagari/netconf-lean4)维护。

下一次实验需要在开始前固定任务，记录 AI 能看到哪些现成答案、谁提供了建模决定或证明提示，以及失败和重试过程。最后再由独立审阅者核对原文与形式化定义。这样才能对“独立完成”作出可复核的判断。
