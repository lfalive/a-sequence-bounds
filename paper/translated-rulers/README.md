# Sliding Sidon sequences with independent block translations

lfalive · Research preprint · First posted 19 December 2026 · Revised 19 December 2026 (v3)

[PDF](paper.pdf) · [LaTeX](paper.tex) · [中文](README.zh.md) · [Citation](CITATION.cff) · [First version](https://github.com/lfalive/math-papers/blob/b0b2b343bca5029a29f25fe26369499f7c73dabc/paper/translated-rulers/paper.pdf) · [Version 2](https://github.com/lfalive/math-papers/blob/3409da24530286f24dd12c4bfa288129221d85ec/paper/translated-rulers/paper.pdf)

Split the nonnegative indices into blocks of $H\ge2$ positions. The construction gives odd residues $x_i$ such that every consecutive window of length $H$ is Sidon in all eight columns $x_i-di$ with $0\le d\le8$ and $d\ne4$. With slopes 0 and 2, negating the second column gives two rulers whose entries add to $2i$. Arbitrary integer lifts work.

## What can be chosen independently?

Version 2 enlarges the translation sets and determines the exact worst case for adjacent lists in Sections 4–9. For modulus $256H^2$ write the translation as $2t_j$ on block $j$. Its low residue is $\ell_j=t_j\bmod 32H$. The rule requires each forward difference of low residues to lie in $[4H,14H]\cup[18H,28H]$ modulo $32H$.

- **Independent blocks.** A fixed alternating bit lets each block choose one of $32H^2+8H$ translations freely. This is the largest common size for independent choices under the rule.
- **Coordinated blocks.** Every block may offer a different list of low residues. At least $8H$ options per block guarantee a path, and $8H-1$ can fail. For integer lists, if every row lacks at most $96H+3$ odd residue classes, a path always exists. One more omission per row can prevent all paths under this rule. These bounds concern this specific construction.
- **One common translation.** Section 8 gives smaller moduli $32H^2$ and $8Hp$ for a single translation shared by all blocks, with $H<p\le2H$ prime.

For varying list sizes the recurrence of Theorem 6 gives the smallest possible number of reachable last residues at every prefix. When $H=2$ and each block offers 15 residues, the successive minima are $15,11,9,8,7,5,1,0$. Every chain of seven such lists works. Eight lists can already fail.

Section 9 varies the two cutoffs in the rule. A wider set of forward differences raises the allowance to $96H+19$ at the same modulus. A long list can miss many classes. The [companion paper on arbitrary lists](../window-rulers/) addresses selection based only on size.

## Partial cell coverage and stability under perturbations

Sections 10–15 give a second list construction. Take a prime $p>H$ and an integer $H\le k\le p-1$ with

$$
Hpk(p-1-k)<(p-1)^2(k+1-H)(k+2-H).
$$

For the two-column example the modulus is $M=12Hp(p-1)$. Row $i$ has $p(p-1)$ cells. Cell $\ell$ consists of the $H$ consecutive residues starting at

$$
i+4H(\lfloor i/H\rfloor\bmod 2)+12H\ell \pmod M.
$$

A row needs a representative in **any $pk$ different cells**. The empty cells may vary by row. For $H=32,p=41,k=39$, the requirement is 1,599 of 1,640 cells. A block chooses a translate of Ruzsa's cyclic Sidon set serving all its rows. We then choose individual marks in order, avoiding those on the preceding $H-1$ rows.

For the selected $x_i$, pair sums of $x_i-i$ in each window have circular distance at least $2H+2$ on distinct unordered index pairs. The same selection works for all integer perturbations of $x_i-i$ whose maximum minus minimum on each window is at most $H$. In particular, the two columns $x_i$ and $2i-x_i$ work simultaneously.

- **Occupancy.** Given any allowance of $o(H^2)$ empty cells per row, suitable parameters require $(1+o(1))H^2$ occupied cells per row. The leading constant is best possible for arbitrary cell locations. Merely having a long list gives no such coverage.
- **Necessary modulus.** Even one cyclic window stable under every perturbation of oscillation at most $H$ needs $M\ge 2H^3-3H^2+H+1$. With unrestricted marks the least modulus is $(2+o(1))H^3$. The list construction above with the given omission allowance uses $(12+o(1))H^3$.

## Verification

- [Lean](lean/TranslatedRulers.lean) proves Theorem 1 for the smaller family of $8H^2$ independent translations, including the separation for eight slopes and the number, oddness and distinctness of the labels.
- [The coordination proof](lean/CoordinatedBlocks.lean) bounds the sizes of incompatible sets, proves the lower bound on reachable residues, and obtains an infinite path whenever the recurrence stays positive. In particular, fewer than $H(96H+4)$ forbidden translations per block suffice.
- [MarkWindows](lean/MarkWindows.lean) and its imports prove the finite two-column specialization for natural number lists with centres $i$, width $H$ and scale $4H$. Its theorem `pair_selection` excludes equal sums in both integer columns by the least-index test. The choice of block translates uses the second moment and an integer tail bound.
- [A reader's check](checks/Check.lean) specializes the constructions and prints axiom dependencies.
- [Integer enumeration](checks/exact.py) covers every relative translation and start in a common period for $2\le H\le6$ and the least prime above $H$. This checks 697,600 cases of Theorem 1 and 3,740,672 cases of the adjacent rule.
- [The profile check](checks/profile.py) computes both extremal bounds by intersecting bit masks for $2\le H\le4$. It also constructs obstructed chains at the sharp threshold.
- [Cell checks](checks/cells.py) exhaust the moment formula for $p=3,5$, test 1,248 windows from sample lists, and rule out 52,204 normalized sets below the stability bound by direct perturbations for $H=2,3$, $1\le T\le4$, and $(H,T)=(4,1)$.
- The general cell theorem, circular spacing, perturbation bounds and asymptotics are proved on paper. The separation proof for the wider rule, extremal constructions, sharpness arguments, alternate moduli and extension to other slopes are on paper. Finite computations only test examples.

From the repository root with the pinned Mathlib cache available, run

```sh
lake build TranslatedRulers CoordinatedBlocks MarkWindows
lake env lean paper/translated-rulers/checks/Check.lean
python paper/translated-rulers/checks/exact.py
python paper/translated-rulers/checks/profile.py
python paper/translated-rulers/checks/cells.py
tectonic paper/translated-rulers/paper.tex
```

This preprint has not been peer reviewed. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of priority is made.
