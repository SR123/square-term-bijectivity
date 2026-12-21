# Finite bijectivity of term maps and a one-unit gap in dispersion

**Søren Riis · Queen Mary University of London**

[Eight-page paper](paper/square-term-bijectivity.pdf) · [LaTeX source](paper/square-term-bijectivity.tex) · [arXiv:2612.09162](https://arxiv.org/abs/2612.09162) · [Lean 1.1.0](lean/README.md) · [Verification report](lean/Lean-verification-1.1.0.pdf)

Can four terms in four variables produce at least $n^3$ distinct outputs on some alphabet of size $n\ge 2$? Each operation symbol has one table shared by all its occurrences. The problem is undecidable. Asking for just one more output gives a deterministic polynomial-time problem.

## The one-unit gap

For every fixed $d\ge 3$, consider $d+1$ terms in $d+1$ variables. All inputs are allowed. At each alphabet size $n$, dispersion is the maximum number of distinct output tuples over all choices of the shared tables.

| Target for some $n\ge 2$ | Decision problem |
|---|---|
| At least $n^d$ outputs | Undecidable |
| At least $n^d+1$ outputs | Decidable in deterministic polynomial time by a minimum cut |

Both classifications persist when success is required at infinitely many sizes or at every sufficiently large size. They hold even over one constant and three binary symbols, with every variable occurring syntactically in every output term.

The key reduction turns a word in a fixed finitely presented group into three terms. Bijectivity forces the relators to fix every point and the word to move a distinguished point. Conversely, a finite quotient separating the word from the identity supplies witnesses on every sufficiently large alphabet. Section 5 gives a polynomial-time algorithm for the separate matrix-affine problem.

The three-variable problem was posed in [Term Coding and Dispersion, Problem 6.1](https://arxiv.org/abs/2602.08110v2). The [earlier one-unit theorem](https://arxiv.org/abs/2504.16265v4) concerns inputs restricted by disequalities. The present gap is on the full cube at a pure power.

## Checking the proofs

[Lean 4.26.0 build instructions](lean/README.md) · [Final theorem](lean/SquareCertificate.lean) · [Clean build and axiom audit](lean/verification.txt)

From the repository root, with Elan installed, run

    cd lean
    lake exe cache get
    bash verify.sh

Version 1.1.0 extends the eight original proof modules with six new ones. It verifies the two strengthenings together and derives the higher-target criterion from the term-cut bounds. The finite-group undecidability result, term-cut bounds, computability and complexity arguments, and the affine comparison remain external. See Section 6 and the [verification guide](lean/README.md) for the scope.

[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/SR123/square-term-bijectivity.svg)](https://pragyaangaur.dev/paperlane/lean/SR123/square-term-bijectivity.html)

## Versions and related material

* The files under [paper](paper/) are the eight-page revision submitted to arXiv on 21 December 2026.
* [arXiv version 1](https://arxiv.org/abs/2612.09162v1) is the six-page paper under its earlier title, *Undecidability of the square term matrix problem*.
* [Zenodo 1.0.0](https://doi.org/10.5281/zenodo.24448188) preserves the original three-page paper, the [worked tutorial](tutorial/how-three-terms-force-a-group.pdf) and the first Lean development. The [tutorial source](tutorial/how-three-terms-force-a-group.tex) and its theorem numbers refer to that earlier paper.

Each PDF builds from its single source file with a standard TeX Live installation. From the repository root, run

```sh
latexmk -cd -pdf paper/square-term-bijectivity.tex
latexmk -cd -pdf tutorial/how-three-terms-force-a-group.tex
```

## Licences

The paper and tutorial are available under CC BY 4.0, and the Lean code under Apache 2.0. [Licence details and upstream attribution](LICENSE.md).
