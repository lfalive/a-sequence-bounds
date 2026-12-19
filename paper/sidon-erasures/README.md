# Sidon erasures in several prime-pair graphs

lfalive · 19 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Choose several even targets. For each target $N$, join two distinct primes exactly when they add to $N$. How many Sidon sets must one delete from the primes to hit every edge in all the graphs? A Sidon set represents each nonzero difference at most once. The deletion family may depend on the targets.

## Results

Put $L=\log X$, $\ell=\log\log X$, and take $k$ distinct targets $\mathcal N$ in $(X/2,X]$. Let $C_2=\prod_{p>2}(1-1/(p-1)^2)$ and $S(N)=\prod_{p>2,\ p\mid N}(p-1)/(p-2)$, with both products over primes.

For every fixed $A>0$, exclude $O_A(X/L^A)$ even integers **before choosing the targets or deletions**. For any selection from the remaining even integers with $1\le k=o(L/\ell)$, the number of Sidon sets required is at least

$$
(1-o(1))e^\gamma\sqrt{\frac{C_2}{2}}\,\frac{\ell}{L^2}
\sqrt{\sum_{N\in\mathcal N} N S(N)}.
$$

When the local factors are comparable, requiring the same deletion family for every graph raises this lower bound by a factor of order $\sqrt{k}$ over the single-target result. If the targets agree modulo every prime up to $L/3$, the lower bound gains a factor of order $k$ over the single-target bound. The weighted result covers any number of targets and partial erasures.

The argument extends the small-difference approach to [Sidon sets of primes](https://arxiv.org/abs/2612.29225). The proof assigns shared deleted vertices to targets, counts all translation collisions within each Sidon set together, and measures the overlap of the permitted residue sets. It uses the classical almost-all binary Goldbach formula and an upper bound sieve for three linear forms. The result leaves an exceptional set and gives a lower bound on the deletion threshold. Its sharpness is open.

## Verification

| Result | Scope | Verification |
| --- | --- | --- |
| Theorems 1 and 2 | Joint and partial erasures, including congruent targets | Paper proof |
| Lemma 3 | Collision bound on disjoint blocks and weighted translation estimate | [Lean 4](lean/SidonErasures.lean) and [reader's check](checks/Check.lean) |
| Proposition 4 | Optimal weights for overlapping supports | Paper proof |
| Small cases | 45,765 finite weighted tests, 396 local products, 96 allocations and an optimization example | [Exact arithmetic](checks/exact.py) |

The Lean results apply to finite sets of natural numbers. The weighted theorem permits arbitrary nonnegative point weights and any majorant on their translates. The analytic estimates and passage to the asymptotic graph bounds are proved in the paper.

From the repository root with the pinned Mathlib cache available, run

```sh
lake build SidonErasures
lake env lean paper/sidon-erasures/checks/Check.lean
python paper/sidon-erasures/checks/exact.py
tectonic paper/sidon-erasures/paper.tex
```

This preprint has not undergone peer review. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of historical priority is made.
