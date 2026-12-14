# 1-动机的周期 · 论文主定理 1.1

[主定理原文](paper/Generalized_Periods_of_One_Motives_AMS.pdf) · [Lean 声明](Periods/Theorem11.lean) · [证明入口](Periods/GeometricConclusion.lean) · [外部结果](EXTERNAL_RESULTS.md)

本项目提供主定理两个结论的**条件形式化**，公开名称为 `Periods.theorem_1_1`。证明采用曲面生成系统的路线。

1. 对给定实现系统中的每个对象 $N$，证明 $`\mathrm{trdeg}_{\mathbb{Q}}\,F(P_N)\geq \dim \mathrm{MT}(N)=\dim \mathrm{Gal}_{\mathrm{mot}}(N)`$。超越次数包括定义域的参数。
2. 当 $F$ 的超越次数有限时，对任意有限个 Deligne 1-动机的直和，证明局部标记和光滑坐标存在。在每个符合定义的局部图中，证明 $C(x)=\sigma(x)=P_M$ 和 $\mathrm{Lie}\,\mathrm{MT}(M)_{\mathbb{C}}\subseteq\mathrm{im}\,d(C^{-1}\sigma)_x$。

## 验证范围

代码显式接收实现系统 `R` 和三项数学假设。

| Lean 参数 | 数学内容 |
| --- | --- |
| `andre` | 给定对象的 Mumford–Tate 群与动机伽罗瓦群相同 |
| `generation` | 由有限曲线对与 Tate 直和生成的张量子商表示，以及各个域嵌入处的比较相容性 |
| `surface` | 该曲面生成系统上的局部标记和点态微分包含关系 |

Lean 验证了从这些条件到两个结论的推导。项目没有在 Lean 内构造有理 Nori 动机范畴，也没有验证其实际实现函子满足上述全部条件。外部结果的出处和适用范围列在 [EXTERNAL_RESULTS.md](EXTERNAL_RESULTS.md)。本包还收录其他各节已经写出的 Lean 证明。全文形式化尚未完成。可查看[逐项对照表](FORMALIZATION_STATUS.md)和[本地验证记录](VERIFICATION.md)。

## 其他章节

| 章节 | 包内成果 | 尚需补足 |
| --- | --- | --- |
| 第 2 节 | 局部传播、极限 Lie 空间、路径比较和固定周期 | 原文几何模型上的滤过、估计和比较条件 |
| 第 3 至 4 节 | 纯张量高度、格点提升、态射与对偶的高度估计 | 外部高度定理、几何分块及有限覆盖的适用性 |
| 第 5 节 | 有界方程、末块引理、给定算术数据下的返回点群成员关系 | 为论文中的几何对象统一构造算术检验数据 |
| 第 6 节 | 张量子商下降、代数闭包下降、半阿贝尔下界和算例 | 各对象的比较实现、群维数及算例中的满核条件 |

## 本地复核

安装 [Elan](https://github.com/leanprover/elan) 和 Git，进入含有 `lakefile.toml` 的目录，依次运行

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

最后一条命令打印主定理的实际类型，检查项目全部声明的传递公理。通过公理审计只表示没有超出 Lean 的三项标准公理，定理参数中的数学假设仍须满足。

## 上传 GitHub

解压后以含有 `lakefile.toml` 的目录为仓库根目录。保留隐藏目录 `.github` 和文件 `.gitignore`。工作流会在推送和拉取请求时构建并运行审计。论文保留原作者的 CC BY 4.0 许可，Lean 代码尚未指定软件许可。
