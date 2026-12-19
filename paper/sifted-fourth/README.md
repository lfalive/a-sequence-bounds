# A cubic criterion for fourth moments on sifted sets

lfalive · Research preprint · First posted 19 December 2026 · Revised 19 December 2026 (v2)

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff) · [First version](https://github.com/lfalive/math-papers/blob/bb29b4734b087d3ce7de4f097b85125ea69e6290/paper/sifted-fourth/paper.pdf)

At each of finitely many primes $p$, remove a set $\Omega_p$ of residue classes of density $\theta_p\le 1/4$. Let $A$ be the integers that remain in an interval of $N\ge2$ consecutive integers, with $N$ at least every active prime. Put $V=\prod_p(1-\theta_p)$.

How much does this sieve improve a fourth-moment bound? For $f$ supported on $A$, consider the inequality

$$
\int_0^1\left|\sum_a f(a)e^{2\pi i a\alpha}\right|^4\,d\alpha
\le K N V^2\left(\sum_a |f(a)|^2\right)^2 .
$$

We ask when a single $K$ works for all allowed interval lengths and locations, and for a family of such sieves. Throughout the family assume $\sum_{p\le y}\theta_p\log p\le C\log y$ for every $y\ge2$, with common $C\ge1$.

## Results

* **Arbitrary forbidden classes of given sizes.** A uniform $K$ exists exactly when the sums $H=\sum_p\theta_p^3$ stay bounded. For a single profile the best constant, maximized over placements, lies between $\tfrac12 e^{H/4}$ and $O_C(e^{8H})$.
* **Fixed forbidden classes.** Let $E_p(\Omega_p)$ count ordered solutions to $a+b=c+d$ in $\Omega_p$ modulo $p$. Put $D_p=E_p(\Omega_p)/p^3-\theta_p^4$. A uniform $K$ exists exactly when the sums $\sum_p D_p$ stay bounded. The best constant for one arrangement is between $\tfrac12\prod_p(1+D_p/(1-\theta_p)^4)$ and $O_C(\prod_p(1+54D_p))$.
* **Hankel matrices indexed by primes.** For a sequence $w$ supported on $N$ consecutive integers, $T_{pq}=w(p+q)$ satisfies $\lVert T\rVert_{\rm op}^2\ll N\lVert w\rVert_2^2/(\log N)^2$ for $N\ge2$. This order is sharp in the worst case.

The two criteria can differ even for identical densities. At primes $p_j$ with $\log p_j$ of order $2^j$, remove $\lfloor p_j/4\rfloor$ classes at each of the first $k$ primes in the sequence. Removing consecutive classes makes the constants diverge as $k$ grows. There also exist placements with bounded constants for all $k$.

The upper bounds use a weighted exchange of the sum and difference in each additive quadruple. A local positive eigenvector supplies weights that account for the shape of each forbidden set. The proof needs the arithmetic large sieve and a logarithmic bound on divisor tails. For the lower bounds, one full period of the sieve suffices.

## All even powers from four onwards

Sections 12–17 extend the two criteria. Take any fixed integer $h\ge2$, allow $0\le\theta_p<1$ and put $\beta_p=1-\theta_p$. Keep the dimension bound above. The normalization for the $2h$-th moment is

$$
N^{h-1}V^h\left(\sum_a |f(a)|^2\right)^h .
$$

For **arbitrary placements**, the constants are uniformly bounded precisely when the allowed densities have a common positive lower bound and the sums $\sum_p\theta_p^{2h-1}$ stay bounded. For instance, at primes with $\log p_j$ of order $2^j$, forbidding $\lfloor p_j/(4j^a)\rfloor$ classes gives the exact cutoff $a>1/(2h-1)$.

For **fixed placements**, assume $\beta_p\ge\delta>0$ throughout the family. Theorem 6 characterizes a uniform bound by the boundedness of $\sum_p D_{p,h}$, where

$$
D_{p,h}=\sum_{r=1}^{p-1}\left|\frac1p\sum_{x\in\Omega_p}e^{2\pi i rx/p}\right|^{2h}.
$$

Without a common lower bound on $\beta_p$, even the normalized sum $\sum_p D_{p,h}/\beta_p^{2h}$ can tend to zero while the restriction constants diverge. Section 13 constructs such a family by adding a short interval to a sparse set of allowed classes.

[Bera and Viswanadham, Theorem 1.1](https://arxiv.org/pdf/2512.21640v3#page=2) cover every real power above two under different hypotheses, including $|\Omega_p|\le M p^{1/4}$. Our criteria allow a positive fraction of classes to be forbidden at arbitrarily large primes, subject to the dimension bound.

## Verification

| Result | Scope | Verification |
| --- | --- | --- |
| Theorems 1 and 4 | Two uniform criteria | Paper proofs |
| Lemmas 2 and 3, Sections 7–10 | Arithmetic large sieve, weighted completions, local Fourier and spectral arguments | Paper proofs |
| Sections 3–6 and 8–10 | Truncation, combination of progression estimates, exchange, scalar spectral inequality and local normalization | [Lean 4](lean/SiftedFourth.lean) and [reader's check](checks/Check.lean) |
| Proposition 5 | Prime-indexed matrices and sharpness | Paper proof |
| Theorem 6, Sections 12–17 | Even moments, exceptional labels, the density example and the multidimensional sieve | Paper proofs |
| Higher moments | 3,024 signed distributions, 2,230 local solutions classified by their bad labels, 20 divisor averages | [Exact arithmetic](checks/higher.py) |
| Finite tests | 459 placements, 8 full periods, 4,544 quadruples from 127 sets and 4,256 vertices in 10 local matrices, plus 12 product expansions | [Exact arithmetic](checks/exact.py) |

The tests use positive integer vectors to certify upper bounds on the largest eigenvalue in the small examples. They also check the reweighting on legal completions at each pair. The uniform theorems are proved in the text.

From the repository root with the pinned Mathlib cache available, run

```sh
lake build SiftedFourth
lake env lean paper/sifted-fourth/checks/Check.lean
python paper/sifted-fourth/checks/exact.py
python paper/sifted-fourth/checks/higher.py
tectonic paper/sifted-fourth/paper.tex
```

This preprint has not undergone peer review. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of historical priority is made.
