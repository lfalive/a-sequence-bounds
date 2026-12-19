# 用度数的最大重数估计二重支配数

lfalive · 2026 年 12 月 20 日 · 研究预印本

[英文论文](paper.pdf) · [LaTeX 源码](paper.tex) · [English](README.md) · [引用信息](CITATION.cff)

给定 $n>2$ 个顶点的有限连通简单图。选取尽可能少的顶点，使每个未选点至少有两个邻点入选。最小的入选点数记为 $\gamma_2$。令 $a$ 为度数至多为二的顶点数，$m$ 为同一种度数出现的最多次数。

## 结论

定理 1 给出

$$
\gamma_2 < a + 0.17541144\,n + 6.46792824\,m.
$$

将度数从小到大排列为 $d_1\le\cdots\le d_n$，令 $q=d_{\lceil n/4\rceil}$。若 $q\ge17$，利用 $n\le4((q-2)m+a)$ 和 $m\ge2$，可得

$$
\gamma_2 + 1\le m(q+a).
$$

这证明了 [Graffiti.pc 猜想 389a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) 中第一四分位度数至少为 17 的情形。当 4 整除 $n$ 时取原定义中的第 $n/4$ 项，其余情形采用[上取整约定](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture389a/)。该推论不覆盖下取整版本的一般情形，也不处理 $q<17$。

## 删点时如何允许一个例外

独立抽样后，有些未选点恰好只有一个邻点入选。把各自可以补选的点组成集合，用超图横截集界估计能共用多少个补点。按随机标签从大到小尝试删除初选点时，允许一个指定邻点失去唯一的入选邻点，并从删除得分中预扣补回它的代价。即使得分不具有单调性，引理 4 仍给出条件相关性估计。第 5 节再把每次只允许一个例外所带来的收益转成可以按度数求和的界。

## 核验范围

在仓库根目录使用 Python 3.10 或更高版本并开启断言。Lean 使用仓库固定的工具链与 Mathlib 缓存。

~~~sh
python paper/quartile-domination/checks/bound.py
lake build QuartileDomination
lake env lean paper/quartile-domination/checks/Check.lean
~~~

- [bound.py](checks/bound.py) 检查 211 个网格点和 83,767 组度数情形，包括网格最右端的单独检验。程序用浮点对数提出整数候选，再用整数不等式独立复验。全部接受条件使用整数或分数，无需参数表或求解器。
- [QuartileDomination.lean](lean/QuartileDomination.lean) 核验有限加权协方差、分层和中心条件平均、指数估计以及最后的整数推论。
- [Check.lean](checks/Check.lean) 合并条件平均不等式，并在给定小数系数上界与度数计数的前提下推出四分位结论。共输出七项声明的公理依赖。
- 图上的选点构造、删除过程中保留的条件、概率输入、超图横截集引理和级数尾界均有纸笔证明。图上的线性界尚未完整形式化。

OpenAI Codex 协助了数学推导、写作和核验。这是一篇未经同行评审的预印本。
