# Mathematical papers and Lean proofs

Preprints and verification material by **lfalive**. Each paper has its own directory. The papers have not been peer reviewed.

| Paper | Read | Verify |
| --- | --- | --- |
| [A degree multiplicity bound for 2-domination](paper/quartile-domination/) | [PDF](paper/quartile-domination/paper.pdf) · [中文](paper/quartile-domination/README.zh.md) | [Lean](paper/quartile-domination/lean/) · [Checks](paper/quartile-domination/checks/) |
| [Sidon selections of pairs with prescribed sums](paper/sidon-pairs/) | [PDF](paper/sidon-pairs/paper.pdf) · [中文](paper/sidon-pairs/README.zh.md) | [Lean](paper/sidon-pairs/lean/) · [Checks](paper/sidon-pairs/checks/) |
| [Sliding Sidon sequences with independent block translations](paper/translated-rulers/) | [PDF](paper/translated-rulers/paper.pdf) · [中文](paper/translated-rulers/README.zh.md) | [Lean](paper/translated-rulers/lean/) · [Checks](paper/translated-rulers/checks/) |
| [Binary cubes in sets sifted by odd primes](paper/xor-cubes/) | [PDF](paper/xor-cubes/paper.pdf) · [中文](paper/xor-cubes/README.zh.md) | [Lean](paper/xor-cubes/lean/) · [Checks](paper/xor-cubes/checks/) |
| [Choosing pairs with distinct subset sums in both coordinates](paper/twin-selections/) | [PDF](paper/twin-selections/paper.pdf) · [中文](paper/twin-selections/README.zh.md) | [Lean](paper/twin-selections/lean/) · [Checks](paper/twin-selections/checks/) |
| [Fourth traces of prime Hankel matrices in short bands](paper/prime-hankel/) | [PDF](paper/prime-hankel/paper.pdf) · [中文](paper/prime-hankel/README.zh.md) | [Lean](paper/prime-hankel/lean/) · [Checks](paper/prime-hankel/checks/) |
| [Simultaneous Sidon selections on overlapping intervals](paper/window-rulers/) | [PDF](paper/window-rulers/paper.pdf) · [中文](paper/window-rulers/README.zh.md) | [Lean](paper/window-rulers/lean/) · [Checks](paper/window-rulers/checks/) |
| [A cubic criterion for fourth moments on sifted sets](paper/sifted-fourth/) | [PDF](paper/sifted-fourth/paper.pdf) · [中文](paper/sifted-fourth/README.zh.md) | [Lean](paper/sifted-fourth/lean/) · [Checks](paper/sifted-fourth/checks/) |
| [Freiman homomorphisms with prescribed lists](paper/freiman-lists/) | [PDF](paper/freiman-lists/paper.pdf) · [中文](paper/freiman-lists/README.zh.md) | [Lean](paper/freiman-lists/lean/) · [Checks](paper/freiman-lists/checks/) |
| [Sidon erasures in several prime-pair graphs](paper/sidon-erasures/) | [PDF](paper/sidon-erasures/paper.pdf) · [中文](paper/sidon-erasures/README.zh.md) | [Lean](paper/sidon-erasures/lean/) · [Checks](paper/sidon-erasures/checks/) |
| [Freiman maps from subsets of integers onto cyclic groups](paper/cyclic-representatives/) | [PDF](paper/cyclic-representatives/paper.pdf) · [中文](paper/cyclic-representatives/README.zh.md) | [Lean](paper/cyclic-representatives/lean/) · [Checks](paper/cyclic-representatives/checks/) |
| [Sidon subsets of arbitrary sets by random affine maps](paper/sidon-subsets/) | [PDF](paper/sidon-subsets/paper.pdf) · [中文](paper/sidon-subsets/README.zh.md) | [Lean](paper/sidon-subsets/lean/) · [Checks](paper/sidon-subsets/checks/) |
| [Avoiding a matching under limited independence](paper/matching-avoidance/) | [PDF](paper/matching-avoidance/paper.pdf) · [中文](paper/matching-avoidance/README.zh.md) | [Lean](paper/matching-avoidance/lean/) · [Checks](paper/matching-avoidance/checks/) |
| [An A-sequence with reciprocal sum exceeding 2.0661062616](paper/a-sequence/) | [PDF](paper/a-sequence/paper.pdf) · [中文](paper/a-sequence/README.zh.md) | [Lean](paper/a-sequence/lean/) · [Checks](paper/a-sequence/checks/) |
| [A thin partition of the primes for simultaneous Goldbach representations](paper/thin-primes/) | [PDF](paper/thin-primes/paper.pdf) · [中文](paper/thin-primes/README.zh.md) | [Lean](paper/thin-primes/lean/) · [Checks](paper/thin-primes/checks/) |
| [A fixed Sidon set of small prime summands](paper/sidon-banks/) | [PDF](paper/sidon-banks/paper.pdf) · [中文](paper/sidon-banks/README.zh.md) | [Lean](paper/sidon-banks/lean/) · [Checks](paper/sidon-banks/checks/) |
| [Extending two Golomb rulers with prescribed row sums](paper/paired-rulers/) | [PDF](paper/paired-rulers/paper.pdf) · [中文](paper/paired-rulers/README.zh.md) | [Lean](paper/paired-rulers/lean/) · [Checks](paper/paired-rulers/checks/) |
| [Disjoint prime pairs for 25,000 prescribed sums near a billion](paper/prime-interval/) | [PDF](paper/prime-interval/paper.pdf) · [中文](paper/prime-interval/README.zh.md) | [Lean](paper/prime-interval/lean/) · [Checks](paper/prime-interval/checks/) |

## Results and scope

- **2-domination.** A linear bound in the order, the largest degree multiplicity and the number of vertices of degree at most two proves Graffiti.pc Conjecture 389a when the first quartile degree is at least 17. The arithmetic certificate uses integers and fractions. Lean verifies selected inequalities.
- **Pairs with prescribed sums.** For large $k$, arbitrary lists of $Ck^{17/6}(\log k)^2$ entries suffice for $k$ distinct targets, with all $2k$ endpoints Sidon together. The same order extends up to $k^{2/3}$ compatible fixed pairs. On graphs, weak Sidon lists of size $C'k^{3/2}/\sqrt{\log k}$ suffice when each closed neighbourhood has size at most $k$.
- **Translated windows.** For eight simultaneous slopes, each block admits $32H^2+8H$ independent translations modulo $256H^2$. A sharp recurrence for coordinated choices allows $96H+3$ missing odd classes per row under the stated rule. Lean verifies the smaller family of $8H^2$ translations and the sufficient conditions for an infinite coordinated choice. A separate list construction gives circular spacing $2H+2$ for pair sums and an asymptotically sharp cell count. The least modulus for stability under integer perturbations of oscillation $H$ is $(2+o(1))H^3$ without lists.
- **Binary cubes.** In dense subsets of odd-prime indices, each dependent vertex saves a factor $O_d(1/\sqrt{\log H})$ in the completion probability. A second prime condition gives a further saving. Lean verifies the three-dimensional counting identity and the exceptional-set bound.
- **Distinct subset sums in two columns.** Lists of $32s^5 2^s+1$ pairs per row suffice if each coordinate is injective within each row. The exponential base is sharp. For disjoint lists of prime pairs, $(3/8+\varepsilon)s^2 2^s$ suffice for large $s$. Lean checks the finite bound.
- **Fourth traces of prime Hankel matrices.** Averaging a four-form sieve over short intervals gives a uniform bound for arbitrary real weights and identifies the typical range of normalized traces. A grid version counts rectangles of prime representations.
- **Simultaneous Sidon selections.** For all large $k$, arbitrary lists of $k^2\exp(O(\sqrt{\log k}))$ integers suffice to make the $2k$ endpoints $x_i,2i-x_i$ jointly Sidon on every $k$ consecutive rows, including mixed sums. For separate columns, the extension bound for at most $b$ prescribed rows per window grows linearly in $b$ up to $\sqrt{k}$. Lean verifies signed recovery, finite repair, a divisor sum and the two-column list selection under graph hypotheses.
- **Fourth moments on sifted sets.** Under a logarithmic sieve-dimension bound and a positive lower bound on the allowed densities, the cubic criterion extends to all even moments $2h\ge4$ with power $2h-1$. Fixed placements are governed by the local Fourier moments. Lean verifies finite parts of the fourth-moment proof.
- **Freiman homomorphisms with prescribed lists.** One partial map takes all $k$ labels on each of $k$ lists of size $k\exp(O(\sqrt{\log k}))$, even after prescribed offsets. Free labels give Sidon representatives with asymptotic constant below 12.983. Lean verifies a finite bound with limiting constant 13.
- **Sidon erasures.** A common family of Sidon sets must hit every prime pair for several targets. Outside a single exceptional set we obtain a joint lower bound, a stronger estimate for congruent targets, and a version for partial erasures. The finite weighted inequality is formalized.
- **Cyclic images** · Any set of at least $2k(\log_2 k)^{\log_2 3}$ integers has a subset mapping bijectively onto the cyclic group of order $k\ge2$ while preserving two-term equalities. The lower bound is $(1-o(1))k\log k$. Lean verifies the finite criteria, including 619 candidates for $k=31$.
- **Sidon subsets** · Random affine maps give every set of $n$ integers a Sidon subset of size at least $(2/(3\sqrt{3})+o(1))\sqrt{n}$. Lean verifies the finite inequality for every auxiliary prime. The paper gives the asymptotic and bounded-representation extensions.
- **Matching avoidance** · For fair eight-wise independent vertex samples on $r$ disjoint edges, the maximum probability of missing every edge is asymptotic to $2/r^2$. Lean verifies the finite bound $4/r^2$ for $r\ge512$. The paper also treats biased sampling and general fixed orders.
- **A-sequence** · A construction with an infinite tail gives the stated lower bound. A 326-term witness exceeds S. C. Yang’s threshold of 2.0660. The [literature notes](paper/a-sequence/checks/literature.md) and exact calculations document the comparison.
- **Thin partitions** · One labelling of the primes works across overlapping intervals. Lean proves the transfer and counting theorems. The paper supplies the analytic argument for the almost-all application.
- **Small summands** · A single Sidon set controls both the height and number of representations. Lean proves the transfer from an explicit estimate. The paper derives that estimate under Dirichlet GRH.
- **Paired rulers** · The exact one-step extension cost depends on additive relations among the row sums. Lean verifies the consecutive one-sided bound. A construction in the paper proves sharpness.
- **Disjoint prime pairs** · For each of 33,554,432 even targets, Lean certifies at least 100,000 ordered pairs in a single prime interval. Any list of up to 25,000 such targets admits disjoint pairs, including repeated targets.

## Reproduce the proofs

The papers share the pinned [Lean toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json). From the repository root run

```sh
lake exe cache get
lake build
lake env lean paper/quartile-domination/checks/Check.lean
python paper/quartile-domination/checks/bound.py
lake env lean paper/sidon-pairs/checks/Check.lean
lake env lean paper/sidon-pairs/checks/CheckAssigned.lean
python paper/sidon-pairs/checks/exact.py
python paper/sidon-pairs/checks/assigned.py
lake env lean paper/translated-rulers/checks/Check.lean
python paper/translated-rulers/checks/exact.py
python paper/translated-rulers/checks/profile.py
python paper/translated-rulers/checks/cells.py
lake env lean paper/xor-cubes/checks/Check.lean
python paper/xor-cubes/checks/exact.py
lake env lean paper/twin-selections/checks/Check.lean
python paper/twin-selections/checks/exact.py
lake env lean paper/prime-hankel/checks/Check.lean
python paper/prime-hankel/checks/exact.py
lake env lean paper/window-rulers/checks/Check.lean
lake env lean paper/window-rulers/checks/CheckJoint.lean
lake env lean paper/window-rulers/checks/CheckPatches.lean
python paper/window-rulers/checks/exact.py
python paper/window-rulers/checks/joint.py
python paper/window-rulers/checks/patches.py
lake env lean paper/sifted-fourth/checks/Check.lean
python paper/sifted-fourth/checks/exact.py
python paper/sifted-fourth/checks/higher.py
lake env lean paper/freiman-lists/checks/Check.lean
lake env lean paper/freiman-lists/checks/Bound.lean
python paper/freiman-lists/checks/exact.py
lake env lean paper/sidon-erasures/checks/Check.lean
python paper/sidon-erasures/checks/exact.py
lake env lean paper/cyclic-representatives/checks/Check.lean
python paper/cyclic-representatives/checks/exact.py
lake env lean paper/sidon-subsets/checks/Check.lean
python paper/sidon-subsets/checks/exact.py
lake env lean paper/matching-avoidance/checks/Check.lean
python paper/matching-avoidance/checks/exact.py
lake env lean paper/a-sequence/checks/Check.lean
lake env lean paper/thin-primes/checks/Check.lean
lake env lean paper/sidon-banks/checks/Check.lean
lake env lean paper/paired-rulers/checks/Check.lean
python paper/paired-rulers/checks/extremizers.py
```

The [prime interval certificate](paper/prime-interval/) uses large integers. Its standalone build is separate from the default targets. Run `lake env python paper/prime-interval/checks/verify.py --replay` to build and replay it over Mathlib.

Each directory contains `README.md`, `README.zh.md`, `paper.pdf`, `paper.tex`, `CITATION.cff`, `lean/` and `checks/`. Each reader’s check restates a result independently of the main theorem’s presentation. The A-sequence checks include two Python scripts. Rebuild any PDF with `tectonic paper/<directory>/paper.tex`.

## 中文索引

- [用度数的最大重数估计二重支配数](paper/quartile-domination/README.zh.md) · 给出关于图的阶数、度数最大重数和低度点数的线性上界，证明 Graffiti.pc 猜想 389a 中第一四分位度数至少为 17 的情形。系数用整数和分数核验，Lean 覆盖部分不等式。
- [指定行和的 Sidon 配对选择](paper/sidon-pairs/README.zh.md) · 对充分大的 $k$，任意 $k$ 个不同目标，每行有 $Ck^{17/6}(\log k)^2$ 个候选就能使全部 $2k$ 个端点共同满足 Sidon 条件。预先固定至多 $k^{2/3}$ 个相容数对时，所需表长仍为同一量级。图上的弱 Sidon 表另有 $C'k^{3/2}/\sqrt{\log k}$ 的充分界。
- [可逐块独立平移的滑动窗口 Sidon 序列](paper/translated-rulers/README.zh.md) · 八个斜率共用每块 $32H^2+8H$ 种独立平移。按低位规则协调时，每行可缺 $96H+3$ 个奇数余类，且门槛精确。另一个列表构造使二项和的圆周间距至少为 $2H+2$，所需格数的渐近首项最优。自由选点且允许每窗振幅 $H$ 的任意整数扰动时，最小模数为 $(2+o(1))H^3$。
- [从每行选一对数，让两列分别具有互异子集和](paper/twin-selections/README.zh.md) · 反向安排区间使两列都能恢复子集，得到最优指数底数 2。素数对还可用匹配降低多项式因子。
- [短带上的素数 Hankel 矩阵四阶迹](paper/prime-hankel/README.zh.md) · 将四个素数条件按标签平均，得到对全部实权重成立的四阶迹上界和几乎处处的最佳、最差量级。另给网格矩形的计数界。
- [重叠窗口中的联合 Sidon 选点](paper/window-rulers/README.zh.md) · 当 $k$ 充分大时，每张表有 $k^2\exp(O(\sqrt{\log k}))$ 个候选，便可让任意连续 $k$ 行的 $2k$ 个端点合在一起满足 Sidon 条件，包括跨列的和。指数 2 最优。若只要求各列分别满足 Sidon 条件，每窗预先固定至多 $b\le\sqrt k$ 行时，充分表长随 $b$ 线性增长。
- [筛集上傅里叶四次矩的立方和判据](paper/sifted-fourth/README.zh.md) · 若保留比例有正下界且对数加权筛维数有界，四次矩的立方和判据可推广到 $2h\ge4$ 次矩，指数为 $2h-1$。固定放置时，使用局部傅里叶矩。
- [带指定候选集的 Freiman 同态](paper/freiman-lists/README.zh.md) · 每表有 $k\exp(O(\sqrt{\log k}))$ 个整数，同一映射就能在每表取遍全部标号，还能为各元素指定偏移。自由分配标号时，Sidon 代表元的渐近上界常数小于 12.983。模数选取对应常数 13 的有限界已用 Lean 证明。
- [多个素数配对图的 Sidon 集删除问题](paper/sidon-erasures/README.zh.md) · 给多个偶数同时删除素数分拆，按允许的余数集合重叠程度估计删除所需的 Sidon 集数。允许少量例外偶数。
- [把整数集的一个子集映满循环群](paper/cyclic-representatives/README.zh.md) · 对每个循环标号都选出一个代表，并保持二项和等式。模 31 时，619 个互异整数就够。
- [用随机仿射映射从任意集合选出 Sidon 子集](paper/sidon-subsets/README.zh.md) · 任意整数集的渐近下界常数达到 $2/(3\sqrt 3)$。有限不等式已用 Lean 验证。
- [有限独立性下，漏掉一个匹配中全部边的最大概率](paper/matching-avoidance/README.zh.md) · 给出固定独立阶数和固定偏置下的渐近主项。八重独立的有限概率界已用 Lean 验证。
- [A 序列的倒数和超过 2.0661062616](paper/a-sequence/README.zh.md) · 含高倒数和构造、超过 2.0660 的 326 项短见证和独立复算。
- [固定素数分组与同时哥德巴赫表示](paper/thin-primes/README.zh.md) · 分组、计数已经形式化，解析估计见正文。
- [用固定的 Sidon 素数集寻找小素加数](paper/sidon-banks/README.zh.md) · 选取与例外界已形式化，论文的解析输入以 Dirichlet 广义黎曼猜想为前提。
- [给定每行总和时，怎样同时延长两把哥隆尺](paper/paired-rulers/README.zh.md) · 精确排除数、达到等号的构造与滑动窗口应用。
- [为十亿附近的 25,000 个指定偶数分配互不重复的素数对](paper/prime-interval/README.zh.md) · 固定区间中的有序分拆计数和批量选取均由 Lean 核验。

## Citation and previous versions

Use the citation file in the paper’s directory and include the Git commit for reproducibility. OpenAI Codex assisted with the mathematics, formalization, checks and writing. Historical priority is not claimed.

The manuscripts from before the directory change remain available as permanent links for [the A-sequence paper](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/note.pdf) and [the thin-partition paper](https://github.com/lfalive/math-papers/blob/304d18f4cb0566da7f4c8f3e9c772609ce1d06ed/paper/thin-primes/thin-primes.pdf).
