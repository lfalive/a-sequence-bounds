# Binary cubes in sets sifted by odd primes

lfalive · 19 December 2026 · Research preprint

[Paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Identify the integers from zero to $H-1$, where $H=2^b$, with $b$-bit words. Addition of words means XOR. Read the resulting word as an ordinary nonnegative integer when testing primality or a congruence.

For $A$ a set of words, $C_d(A)$ counts ordered choices of a base point and $d$ directions for which all $2^d$ vertices belong to $A$. Zero and dependent directions count. Write $F=|A|$, $m=d+1$ and $R=2^d-m$. For nonempty $A$, the ratio $C_d(A)/F^m$ is the probability that $m$ independent, uniformly chosen elements of $A$ complete to a cube in $A$. The chosen words are the base point and its $d$ immediate neighbors.

## Main estimates

Fix $d\ge2$. For some $\eta_d>0$ and sufficiently large $H$, assume $F\ge H\exp(-\eta_d\sqrt{\log H})$. All logarithms below are natural.

| Conditions on every $x\in A$ | Upper bound for $C_d(A)/F^m$, up to a factor depending only on $d$ |
| --- | --- |
| $2x+1$ is prime | $(\log H)^{-R/2}$ |
| $2x+1$ and $n-2x-1$ are prime, for positive even $n$ | $(\mathfrak S(n)/\log H)^R$ |

Here $\mathfrak S(n)$ is the binary Goldbach singular series, including the factor at two. For the full prime-pair set in the second row the result holds, without the density hypothesis, for all but $O_B(H/(\log H)^B)$ even $n$ in $(2H,4H]$ for each fixed $B>0$. This uses [Akeno, Theorem 1.1](https://arxiv.org/pdf/2606.29559#page=3) at modulus one. No lower bound for every even integer is asserted.

For $d=3$ a separate finite estimate uses only the modulus 15. For every subset of the odd-prime indices,

$$
 C_3(A)\le(8/15)^4F^4+\big((32/15)^4-(8/15)^4\big)H^2F^2r^{b-3}+8F^3,\qquad
 r=\sqrt{(8+\sqrt{43})/16}<2^{-1/16}.
$$

The Fourier mass of the allowed classes modulo 15 is $(4/3)(8/5)=32/15$. Removing the zero tuple gives the coefficient of the middle term. The final term accounts for the possible primes 3 and 5. For $F\ge H^{31/32}$ this gives $C_3(A)/F^4\le(8/15)^4+o(1)$. With this density the explicit bound is below $F^4/8$ for every $b\ge1604$. This is the first such threshold for the numerical estimate used in Proposition 3.

## Proof and checks

The $R$ dependent words are XORs of distinct odd subsets of the chosen $m$ words. Expand the ordinary Fourier series of a square sieve weight on each dependent word. A nonconstant phase can be viewed as a matrix with one chosen word indexing the rows. It factors over the bits. Each block of $\lceil\log_2 q\rceil$ bits gives a contraction for an odd common denominator $q>1$. Only the selected frequencies enter that denominator. This allows a sieve level of order $\exp(c_d\sqrt{\log H})$.

All theorems have paper proofs. The [finite checks](checks/exact.py) use Python 3.10 or newer with only the standard library. They verify all 3,374 nonzero frequency triples modulo 15, seven square weights on a full period, and 48 comparisons of two cube counts. They also reproduce the table in Section 9. [Lean](lean/BinaryCubes.lean) verifies the equality between the three-dimensional face count and the count from four basis vertices, including degenerate cubes. It also checks the loss of at most $4|E|F^3$ from a set of exceptional vertices $E$ for a natural-valued majorant. The module also verifies the integer comparison for $b\ge1604$ in Proposition 3. The phase estimates and the analytic sieve arguments are paper proofs. To run the [Lean checks](checks/Check.lean) from the repository root with the pinned Mathlib cache available, run

```sh
lake build BinaryCubes
lake env lean paper/xor-cubes/checks/Check.lean
```

From this directory run

```sh
python checks/exact.py
tectonic paper.tex
```

OpenAI Codex assisted with the mathematics, checks and writing. This research preprint has not undergone peer review. No claim of historical priority is made.
