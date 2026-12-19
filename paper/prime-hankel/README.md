# Fourth traces of prime Hankel matrices in short bands

lfalive · 19 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Take a large even integer $n$, a width $H$ and any subset of the primes up to $n+2H$. Use these primes to index a matrix $A$. Put an arbitrary real coefficient $w_i$ on entries with $p+q=n+2i$ for $0\le i<H$, and zero elsewhere. Let $r_i$ be the number of ordered prime pairs giving that sum within the chosen prime set.

Write $L=\log n$, $W=\sum_i w_i^2$, $U=\sum_i w_i^4$, $M=\operatorname{tr}(A^2)=\sum_i r_iw_i^2$, $D=\sum_i r_i w_i^4$ and $G=\operatorname{tr}(A^4)$. The ratio $G/M^2$ measures the concentration of the squared singular values.

## Results

* For $cL\le H=o(n)$ with fixed $c>0$, uniformly over the prime set and coefficients,

$$
D\le G\le 2WM+(C_4+o(1))\frac{nH}{L^4}W^2 .
$$

A second upper bound replaces $2WM$ by $D+(2C_3+o(1))nHU/L^3$. The paper gives the constants as convergent Euler products.

* When $H\sim\log_2 n$, set $X=n/H^3$. For all sufficiently large $n$, the condition $M/W\ge146X$ suffices for $G/M^2<1/X$ when $W>0$. The minimum count $\min_i r_i\ge146X$ therefore suffices for all coefficient vectors. A uniform conclusion requires $\min_i r_i>X$. The result leaves a gap between the multipliers and gives no explicit starting point.
* Let $cL\le H\le CL$ for fixed positive $c<C$ and include all primes below $n$. For any fixed $B>0$ remove $O_{B,c,C}(Y/(\log Y)^B)$ even starting points from $(Y,2Y]$. On the remaining points $G\asymp_{c,C}D$ simultaneously for all coefficients, widths and eligible prime sets. Equal nonzero coefficients yield the smallest order $L/n$ of the normalized trace. A suitable single coefficient gives the largest order $L^2/n$.

## Prime pairs on grids

Section 9 considers an array of integers $p=u+s(Bi+j)$ with any number of rows, $B$ columns, $B$ a power of two comparable to $\sqrt n$, and $s=1$ or $2$. Mark any subset of cells for which $3\le p<n$ and $p,n-p$ are prime. If the zero-one matrix $T$ has $F$ marks and $\mathfrak s(n)$ is the binary Goldbach singular series, then

$
\operatorname{tr}((TT^\top)^2)\ll \sqrt n\, F + n^2\mathfrak s(n)^4/(\log n)^8.
$

The exact upper bound uses the fourth moment of the forbidden classes $\{0,n\}$ at each odd prime. In particular, $\operatorname{tr}((TT^\top)^2)/F^2\ll (\log n)^{-\alpha}$ follows for $\alpha=1,2$ if $F\gg n\mathfrak s(n)^2/(\log n)^{4-\alpha/2}$.

The main estimate separates rectangles with a repeated index and uses an upper bound sieve on the remaining four prime conditions. The third moment of their singular series controls all weights at once. The [companion restriction estimate](../sifted-fourth/README.md) also gives an operator bound applicable to shorter bands. The almost-all result uses a classical binary Goldbach estimate and leaves exceptional starting points.

## Verification

| Result | Scope | Verification |
| --- | --- | --- |
| Theorems 1 and 3 | Uniform trace bounds and almost-all orders | Paper proofs |
| Section 3, Lemma 4 and Corollary 2 | Finite trace decomposition, grouping by labels, cubic moment inequality and numerical implication | [Lean 4](lean/PrimeHankel.lean) and [reader's check](checks/Check.lean) |
| Lemma 5 | Comparison of multiplicative sums on a downward-closed family | Lean 4. The large sieve and the denominator estimate are proved in the paper. |
| Lemma 6 and Section 7 | Singular series limits and the two constants | Paper proof with [exact finite comparisons](checks/exact.py) |
| Theorem 7 | Grid bound from eight linear forms | Paper proof. Exact tests cover 144 grids and 4,908 nondegenerate ordered rectangles. |

The numerical check uses 1,228 odd primes through 10,000 and the proven bound on the product tail. It also tests 1,274 cutoff comparisons, 150 signed or single-coefficient matrices and 13,288 nonempty label quadruples across those matrices. The finite Lean trace bound requires a cubic moment estimate on the counts of starting primes. The paper derives that estimate asymptotically. Neither the threshold on the representations nor the final normalized bound is asserted for every even integer.

From the repository root with the pinned Mathlib cache available, run

```sh
lake build PrimeHankel
lake env lean paper/prime-hankel/checks/Check.lean
python paper/prime-hankel/checks/exact.py
tectonic paper/prime-hankel/paper.tex
```

This preprint has not undergone peer review. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of historical priority is made.
