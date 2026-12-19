# Sliding Sidon sequences with independent block translations

lfalive · Research preprint · First posted 19 December 2026 · Revised 19 December 2026 (v2)

[PDF](paper.pdf) · [LaTeX](paper.tex) · [中文](README.zh.md) · [Citation](CITATION.cff) · [First version](https://github.com/lfalive/math-papers/blob/b0b2b343bca5029a29f25fe26369499f7c73dabc/paper/translated-rulers/paper.pdf)

Split the nonnegative indices into blocks of $H\ge2$ positions. The construction gives odd residues $x_i$ such that every consecutive window of length $H$ is Sidon in all eight columns $x_i-di$ with $0\le d\le8$ and $d\ne4$. With slopes 0 and 2, negating the second column gives two rulers whose entries add to $2i$. Arbitrary integer lifts work.

## What can be chosen independently?

The revision enlarges the translation sets and determines the exact worst case for adjacent lists in Sections 4–9. For modulus $256H^2$ write the translation as $2t_j$ on block $j$. Its low residue is $\ell_j=t_j\bmod 32H$. The rule requires each forward difference of low residues to lie in $[4H,14H]\cup[18H,28H]$ modulo $32H$.

- **Independent blocks.** A fixed alternating bit lets each block choose one of $32H^2+8H$ translations freely. This is the largest common size for independent choices under the rule.
- **Coordinated blocks.** Every block may offer a different list of low residues. At least $8H$ options per block guarantee a path, and $8H-1$ can fail. For integer lists, if every row lacks at most $96H+3$ odd residue classes, a path always exists. One more omission per row can prevent all paths under this rule. These bounds concern this specific construction.
- **One common translation.** Section 8 gives smaller moduli $32H^2$ and $8Hp$ for a single translation shared by all blocks, with $H<p\le2H$ prime.

For varying list sizes the recurrence of Theorem 6 gives the smallest possible number of reachable last residues at every prefix. When $H=2$ and each block offers 15 residues, the successive minima are $15,11,9,8,7,5,1,0$. Every chain of seven such lists works. Eight lists can already fail.

Section 9 varies the two cutoffs in the rule. A wider set of forward differences raises the allowance to $96H+19$ at the same modulus. A long list can miss many classes. The [companion paper on arbitrary lists](../window-rulers/) addresses selection based only on size.

## Verification

- [Lean](lean/TranslatedRulers.lean) proves Theorem 1 for the smaller family of $8H^2$ independent translations, including the separation for eight slopes and the number, oddness and distinctness of the labels.
- [The coordination proof](lean/CoordinatedBlocks.lean) bounds the sizes of incompatible sets, proves the lower bound on reachable residues, and obtains an infinite path whenever the recurrence stays positive. In particular, fewer than $H(96H+4)$ forbidden translations per block suffice.
- [A reader's check](checks/Check.lean) specializes to the two columns and prints the axiom dependencies of both modules.
- [Integer enumeration](checks/exact.py) covers every relative translation and start in a common period for $2\le H\le6$ and the least prime above $H$. This checks 697,600 cases of Theorem 1 and 3,740,672 cases of the adjacent rule.
- [The profile check](checks/profile.py) computes both extremal bounds by intersecting bit masks for $2\le H\le4$. It also constructs obstructed chains at the sharp threshold.
- The separation proof for the wider rule, extremal constructions, sharpness arguments, alternate moduli and extension to other slopes are on paper. Finite computations only test examples.

From the repository root with the pinned Mathlib cache available, run

```sh
lake build TranslatedRulers CoordinatedBlocks
lake env lean paper/translated-rulers/checks/Check.lean
python paper/translated-rulers/checks/exact.py
python paper/translated-rulers/checks/profile.py
tectonic paper/translated-rulers/paper.tex
```

This preprint has not been peer reviewed. OpenAI Codex assisted with the mathematics, formalization, checks and writing. No claim of priority is made.
