# 筛集上傅里叶四次矩的立方和判据

lfalive · 研究预印本 · 首发于 2026 年 12 月 19 日 · 2026 年 12 月 19 日修订（第二版）

[阅读论文](paper.pdf) · [LaTeX 源码](paper.tex) · [English](README.md) · [引用信息](CITATION.cff) · [首版](https://github.com/lfalive/math-papers/blob/bb29b4734b087d3ce7de4f097b85125ea69e6290/paper/sifted-fourth/paper.pdf)

取有限多个素数。对每个素数 $p$，删去一组剩余类 $\Omega_p$，所占比例为 $\theta_p\le1/4$。在连续 $N$ 个整数中，记通过所有筛选的集合为 $A$，预期密度为 $V=\prod_p(1-\theta_p)$。要求 $N\ge2$ 且不小于筛选所用的每个素数。

给定支撑于 $A$ 的函数 $f$，考虑不等式

$$
\int_0^1\left|\sum_a f(a)e^{2\pi i a\alpha}\right|^4\,d\alpha
\le K N V^2\left(\sum_a |f(a)|^2\right)^2 .
$$

哪些筛法可以共用一个常数 $K$，对所有允许的区间长度和位置都成立？假设所考察的每组筛法都满足 $\sum_{p\le y}\theta_p\log p\le C\log y$，其中 $y\ge2$，常数 $C\ge1$ 统一。

## 主要结果

* **只规定禁类个数，位置任取**。存在统一常数的充要条件是立方和 $H=\sum_p\theta_p^3$ 一致有界。固定各素数的禁类个数后，对所有位置取最坏情况，最优常数介于 $\tfrac12 e^{H/4}$ 与 $O_C(e^{8H})$ 之间。
* **禁类位置也固定**。令 $E_p(\Omega_p)$ 为 $\Omega_p$ 内满足 $a+b=c+d\bmod p$ 的有序四元组个数，定义 $D_p=E_p(\Omega_p)/p^3-\theta_p^4$。此时充要条件是 $\sum_pD_p$ 一致有界。对一组给定的禁类，最优常数介于 $\tfrac12\prod_p(1+D_p/(1-\theta_p)^4)$ 与 $O_C(\prod_p(1+54D_p))$ 之间。
* **素数下标的 Hankel 矩阵**。若序列 $w$ 支撑于连续 $N\ge2$ 个整数，则矩阵 $T_{pq}=w(p+q)$ 满足 $\lVert T\rVert_{\rm op}^2\ll N\lVert w\rVert_2^2/(\log N)^2$。在最坏情况下，此量级不能改进。

这两条判据可以区分密度完全相同的禁类。取 $\log p_j$ 与 $2^j$ 同阶的素数列，在前 $k$ 个素数处各删去 $\lfloor p_j/4\rfloor$ 个剩余类。若每处都删去连续的类，最优常数随 $k$ 增大趋于无穷。也存在另一种选法，使所有 $k$ 的常数都有统一上界。

上界证明给每个加法四元组的和与差分配权重，再用局部正特征向量反映禁类分布。所需的筛法输入为算术大筛不等式，另用对数加权控制大因数的贡献。下界只需考察一个完整周期。

## 四次及以上的所有偶次矩

第 12 至 17 节把两个判据推广到任意固定整数 $h\ge 2$。允许 $0\le\theta_p<1$，记 $\beta_p=1-\theta_p$，仍要求上述对数加权和有统一上界。对 $2h$ 次矩使用的归一化因子为

$$
N^{h-1}V^h\left(\sum_a |f(a)|^2\right)^h .
$$

**任意放置禁类。** 统一常数存在当且仅当所有保留比例都有共同的正下界，且 $\sum_p\theta_p^{2h-1}$ 一致有界。例如取 $\log p_j$ 与 $2^j$ 同阶的素数列，每处禁用 $\lfloor p_j/(4j^a)\rfloor$ 类，判据恰为 $a>1/(2h-1)$。

**固定放置禁类。** 假设各处 $\beta_p\ge\delta>0$。定理 6 给出的充要条件是 $\sum_pD_{p,h}$ 一致有界，其中

$$
D_{p,h}=\sum_{r=1}^{p-1}\left|\frac1p\sum_{x\in\Omega_p} e^{2\pi i rx/p}\right|^{2h}.
$$

如果保留比例没有共同的正下界，即使 $\sum_p D_{p,h}/\beta_p^{2h}$ 趋于零，最优常数仍可能趋于无穷。第 13 节给出一个例子，在一批稀疏的保留类里增加一小段连续区间，就能让权重集中到这段区间。

[Bera 与 Viswanadham 的定理 1.1](https://arxiv.org/pdf/2512.21640v3#page=2) 处理所有大于二的实数次矩，所用条件包括 $|\Omega_p|\le M p^{1/4}$。在满足对数加权和要求时，本文的判据允许在任意大的素数处禁用固定正比例的类。

## 验证范围

| 结果 | 范围 | 验证方式 |
| --- | --- | --- |
| 定理 1、4 | 两个一致有界判据 | 论文证明 |
| 引理 2、3 和第 7–10 节 | 算术大筛、带权补全、局部傅里叶分析与谱估计 | 论文证明 |
| 第 3–6、8–10 节 | 截断、等差数列估计的合并、和差交换、谱界中的标量不等式与局部归一化 | [Lean 4 源码](lean/SiftedFourth.lean) 与[读者核验](checks/Check.lean) |
| 命题 5 | 素数下标的矩阵估计和最优量级 | 论文证明 |
| 定理 6 和第 12 至 17 节 | 偶次矩、异常标签、保留比例反例及高维大筛 | 论文证明 |
| 高次矩算例 | 3,024 组带符号的局部分布、2,230 个按异常标签分类的局部解及 20 组因数平均值 | [精确算术](checks/higher.py) |
| 有限算例 | 459 种禁类、8 个完整周期、127 个集合中的 4,544 个四元组和 10 个局部矩阵的 4,256 个顶点，另有 12 个乘积展开算例 | [精确算术](checks/exact.py) |

小规模矩阵测试使用正整数向量验证最大特征值的上界，并逐对核对合法补全的权重归一化。对一般筛族的结论由正文证明。

准备好仓库锁定版本的 Mathlib 缓存后，在仓库根目录运行

```sh
lake build SiftedFourth
lake env lean paper/sifted-fourth/checks/Check.lean
python paper/sifted-fourth/checks/exact.py
python paper/sifted-fourth/checks/higher.py
tectonic paper/sifted-fourth/paper.tex
```

这份预印本尚未经过同行评审。OpenAI Codex 协助了数学推导、形式化、测试与写作。本文不主张历史优先权。
