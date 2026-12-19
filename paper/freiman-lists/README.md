# Freiman homomorphisms with prescribed lists

lfalive · 19 December 2026 · Research preprint

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [中文说明](README.zh.md) · [Citation](CITATION.cff)

Let $A_1,\dots,A_k$ be arbitrary sets of integers. For all sufficiently large $k$, if every list has size at least

$$
k\exp\!\left(B\sqrt{\log k}\right)
$$

for an absolute constant $B$, one can assign labels modulo $k$ to a subset of their union so that

- every label occurs in every list
- $x+y=u+v$ among labelled integers implies $f(x)+f(y)=f(u)+f(v)$ modulo $k$.

The lists may overlap arbitrarily. One can even specify an arbitrary offset $b_i(x)$ at each entry and require every value of $f(x)-b_i(x)$ to occur in each list. In particular, choose $x_i\in A_i$ of label $i$ to get distinct representatives for which all equalities of pair sums persist on the indices modulo $k$.

When the labels may be assigned freely, one projection and Hall's theorem give **Sidon representatives from lists of size $12.983 k^2$ for large $k$**. Equal sums of representatives force equality of the two unordered index pairs, including repetitions. For $k\ge26$ and any prime $p$ with $2(p-1)>5k$, a sufficient size is

$$
\left\lceil\frac{26kp}{5}\right\rceil.
$$

For instance, $12{,}735$ choices per list suffice for $k=31$ and $p=79$. The argument penalizes both missing hits and repeated hits on one label. Integrality improves the estimate when a large group of lists could violate Hall's condition. For fixed $h\ge2$, the least guaranteed list size for representatives whose $h$-term sums determine all multisets of indices is $\Theta_h(k^h)$. The lower bound follows by taking all lists equal to an interval.

Several random affine maps to the circle determine the labels. Small rounding errors preserve additive relations. The main estimate controls a high moment of the weighted count for each label. We group integer Fourier matrices by rational rank and count exceptional frequencies by bounding the growth of sums of their coordinates. Each extra coordinate gives a Sidon colour. Translating the label by a fixed shift for each colour preserves equal sums, even if the order of the summands differs across coordinates. The resulting Fourier estimate in Proposition 6 is uniform over all input lists.

For identical lists, [Freiman maps from subsets of integers onto cyclic groups](../cyclic-representatives/) gives a sharper upper bound and a lower bound of order $k\log k$.

## Verification

- [FreimanLists.lean](lean/FreimanLists.lean) bounds the number of reductions of integer vectors in a rational subspace modulo any positive integer. It also proves the finite count in Section 12. Bounded defects spanning at most $s$ dimensions over the rationals allow at most $|E|^s k^s$ frequencies, where $E$ contains the defects and zero. The estimate applies to every positive modulus.
- The same module proves the finite Sidon bound for arbitrary lists of integers, reusing the affine moment identities and Ruzsa's construction in [Sidon subsets](../sidon-subsets/).
- [Check.lean](checks/Check.lean) deduces the box bound $(2B+1)^{ts}k^s$ when the defect vectors lie in $[-B,B]^t$. The same file verifies the first Sidon criterion. The axiom checks use only propositional extensionality, classical choice and quotient soundness.
- [Bound.lean](checks/Bound.lean) verifies the sharper finite Sidon bound of Theorem 9 and the $12{,}735$ example.
- [exact.py](checks/exact.py) compares second and fourth moments computed in two ways on finite circles of order $8k$, for $k=3,4,6$. It checks the colour Fourier formula, mixed orders of summands, small Hall assignments and lifting identities on 1,219 subsets of units. The growth and continuous Fourier estimates, the case $h>2$ and the asymptotic theorems have paper proofs.

From the repository root with the pinned Mathlib cache available, run

~~~sh
lake build FreimanLists
lake env lean paper/freiman-lists/checks/Check.lean
lake env lean paper/freiman-lists/checks/Bound.lean
python paper/freiman-lists/checks/exact.py
tectonic paper/freiman-lists/paper.tex
~~~

This preprint has not been peer reviewed. OpenAI Codex assisted with the mathematics, formalization, tests and writing. No claim of historical priority is made.
