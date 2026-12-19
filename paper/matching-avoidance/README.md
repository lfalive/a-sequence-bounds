# Avoiding a matching under limited independence

lfalive · 19 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Sample the vertices of $r$ disjoint edges, each with probability $q$. Every set of at most $k$ endpoint bits must be independent. Let $M_{k,q}(r)$ be the largest probability that no edge has both endpoints sampled. Write $M_k(r)$ for the fair case $q=1/2$.

With full independence the answer is $(1-q^2)^r$. For fixed $k$ it can be much larger. For every fixed integer $t\ge1$ the paper proves

$$
M_{4t}(r)=\frac{t!}{r^t}\left(1+\frac{3t}{\sqrt[3]{2}}\,r^{-1/3}+O_t(r^{-1/2})\right).
$$

For example, the leading constant in $r^2 M_8(r)$ is **2**. Applying the [all-ones bound](https://arxiv.org/abs/1201.3261) to the indicators of missing individual edges gives 18. Tracking both endpoint signs retains additional moment constraints. The polynomial dual depends on two counts, the number of edges with both endpoints sampled and the number with neither sampled.

## Results and verification

| Result | Scope | Verification |
| --- | --- | --- |
| Theorems 1 and 2 | Two terms at order $4t$ for $0<q\le1/2$, and a different exponent for $q>1/2$ | Paper proof |
| Theorem 3 | When $r^{1/4}(q-1/2)\to\delta$, the limit of $r M_{4,q}(r)$ is $1/(1+32\max(\delta,0)^4)$ | Paper proof |
| Theorem 4 | Leading term for every fixed $k\ge1$ and $0<q<1$ | Paper proof |
| Theorem 5 | Finite parameterized bound for fair eight-wise independence, including $M_8(r)\le4/r^2$ for every $r\ge512$ | Paper and [Lean](lean/MatchingAvoidance.lean) |
| Small instances | Twelve exact optima at $r=8,16,32$, plus 25 boundary cases | [Rational arithmetic](checks/exact.py) |

[MatchingAvoidance.lean](lean/MatchingAvoidance.lean) proves the score expectation, the one-parameter estimate and the uniform bound for finite sample spaces with arbitrary nonnegative probability weights. The [reader's check](checks/Check.lean) starts from inclusion probabilities $2^{-j}$ for every set of $j\le8$ endpoints. Its axiom check uses only propositional extensionality, classical choice and quotient soundness.

[exact.py](checks/exact.py) reconstructs both a probability distribution and a polynomial upper bound from each listed basis. It checks all orbit constraints and equality of the bounds with Python's standard library. It also enumerates sign strings through eight edges and verifies the polynomial coefficient signs in Theorem 5.

From the repository root, with the pinned Mathlib cache available, run

```sh
lake build MatchingAvoidance
lake env lean paper/matching-avoidance/checks/Check.lean
python paper/matching-avoidance/checks/exact.py
tectonic paper/matching-avoidance/paper.tex
```

This preprint has not undergone peer review. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of historical priority is made.
