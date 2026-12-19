# 多个素数配对图的 Sidon 集删除问题

lfalive · 2026 年 12 月 19 日 · 研究预印本

[阅读论文](paper.pdf) · [LaTeX 源码](paper.tex) · [English](README.md) · [引用信息](CITATION.cff)

给定若干偶数目标。对每个目标 $N$，把和为 $N$ 的两个不同素数连成一条边。若一个整数集合的每个非零差至多出现一次，就称它为 Sidon 集。要从素数中删去多少个 Sidon 集，才能让这些图中的每一条边都失去至少一个端点？删除者可以看到全部目标后再挑选集合，各集合之间允许重叠。

## 主要结果

记 $L=\log X$，$\ell=\log\log X$，从 $(X/2,X]$ 中取 $k$ 个不同的偶数，组成目标集合 $\mathcal N$。令 $C_2=\prod_{p>2}(1-1/(p-1)^2)$，$S(N)=\prod_{p>2,\ p\mid N}(p-1)/(p-2)$，其中 $p$ 均为素数。

任给固定的 $A>0$，可以**在选取目标和删除集合之前**剔除 $O_A(X/L^A)$ 个例外偶数。只要全部目标都在剩余的偶数中且 $1\le k=o(L/\ell)$，删除所需的 Sidon 集个数至少为

$$
(1-o(1))e^\gamma\sqrt{\frac{C_2}{2}}\,\frac{\ell}{L^2}
\sqrt{\sum_{N\in\mathcal N}N S(N)}.
$$

若各目标的局部因子相近，同时消去 $k$ 个目标的下界较单目标提高约 $\sqrt{k}$ 倍。若所有目标对每个不超过 $L/3$ 的素数都同余，下界的增益可达 $k$ 的量级。带权定理还允许任意目标个数，并能处理每张图只消去部分边的情况。

证明沿用 [Bailleul 与 Riblet 在素数 Sidon 集中使用的小差法](https://arxiv.org/abs/2612.29225)，把多个图共享的已删端点分配给各目标，合并统计同一 Sidon 集内所有平移碰撞，再利用各目标允许的剩余类之间的重叠。文中使用了几乎所有偶数的二元哥德巴赫渐近公式，以及对三个线性式的上界筛。结论保留例外集，删除下界是否达到正确量级仍待研究。

## 验证范围

| 结果 | 范围 | 验证方式 |
| --- | --- | --- |
| 定理 1、2 | 同时删除、部分删除和同余目标 | 论文证明 |
| 引理 3 | 不交分块的碰撞计数和带权平移不等式 | [Lean 4 源码](lean/SidonErasures.lean) 与[读者核验](checks/Check.lean) |
| 命题 4 | 剩余类重叠时的最优权重 | 论文证明 |
| 小规模算例 | 45,765 个带权测试、396 个局部乘积、96 种端点分配和一个最优化实例 | [精确算术](checks/exact.py) |

Lean 定理适用于自然数的有限子集，带权形式允许在每个点上指定非负权重，再对平移后的权重取任意上界。素数计数估计和从有限式到渐近结果的推导由正文证明。

准备好仓库锁定版本的 Mathlib 缓存后，在仓库根目录运行

```sh
lake build SidonErasures
lake env lean paper/sidon-erasures/checks/Check.lean
python paper/sidon-erasures/checks/exact.py
tectonic paper/sidon-erasures/paper.tex
```

这份预印本尚未经过同行评审。OpenAI Codex 协助了数学推导、形式化、测试与写作。本文不主张历史优先权。
