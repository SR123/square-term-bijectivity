# Finite bijectivity of term maps and a one-unit gap in dispersion

Lean verification package 1.1.0 · Søren Riis · 21 December 2026

This project extends the original [version 1.0.0](https://doi.org/10.5281/zenodo.24448188) for the revised eight-page manuscript. The version number identifies the accompanying Lean package. The original archive has not been changed. The eight original .lean source files are byte-for-byte unchanged. Six additional modules import those sources. The separate driver CheckCertificate.lean audits all 14 modules. OpenAI Codex (GPT-6) developed and tested the extensions and audit driver.

## Reproducing the check

Use Elan with Lean 4.26.0, Git, Bash and either shasum or sha256sum. From the repository root run

    cd lean
    lake exe cache get
    bash verify.sh

The first command obtains the dependencies and their prebuilt libraries. It can be omitted if the pinned dependencies are already available in .lake/packages. The second checks source hashes, builds both default Lake targets with warnings fatal and runs the axiom audit. Do not run lake update when reproducing this version. No project binaries are required or shipped.

The final output should include “PASS 14 modules, 932 declarations” and “Certificate checks passed.” The count includes generated declarations. It is not a count of mathematical theorems. A successful audit allows only propext, Classical.choice and Quot.sound, and fails on sorryAx or other additional axioms. To inspect the main results interactively, open SquareCertificate.lean or run

    lake env lean -DwarningAsError=true CheckCertificate.lean

The audit traverses the dependency closure in Lean's checked environment. The toolchain and imported Mathlib are trusted in the usual way. No third-party certification authority or digital signature is claimed.

## Statements and coverage

The compiler uses a constant o and binary operations D, G, H. A single Tables value governs all occurrences. HasFiniteQuotient means that the word has nonidentity image under a surjective homomorphism from the presented group to a finite group. The group and its quotient map may depend on the word.

The main declaration is SquareBijection.Full.revised_certificate in SquareCertificate.lean. For each d ≥ 3 and list of defining relators there is one explicit construction from words to tuples. For each word the same tuple works for all three quantifiers. Ix d is Option (Fin d), with none denoting the final input or output. Both index sets therefore have d+1 elements. The code writes d = k+3. The choice k = 0 includes the four-input case.

* Every variable occurs syntactically in every output. This makes no assertion about essential dependence under specific tables.
* The maximum number of outputs over all common tables is at most n^d. Word survival gives equality at every sufficiently large n. Failure gives strict inequality at every n ≥ 2.
* ThreeSizes asserts that success at some n ≥ 2, infinitude of the set of successful sizes n ≥ 2, and success at all sufficiently large n are each equivalent to the indicated proposition. No uniform choice of the operation tables across different sizes is required.
* Full.upper_from_cut gives all three equivalences with d+1 ≤ rho for the target n^d+1, for arbitrary tuples in the fixed signature, assuming exactly the two numerical bounds of (7) and s > 0. Full.disp_mono supplies monotonicity. The signature-independent upper_sizes and upper_tagged are numerical theorems for general dispersion functions with their stated hypotheses.

The cofinite conclusion for the lower target is specific to the compiled family. The direct-power argument gives infinitude from a single witness for arbitrary term tuples in the fixed signature. It does not assert cofiniteness for arbitrary tuples.

## Guide to the source

| File | Main declarations and mathematical role |
|---|---|
| SquareSizes.lean | cyclic_at_size embeds the orbit with the identity at zero for n ≥ max(card Q, 2m+1). It allows the tags to overlap the orbit. eventually_cyclic, triple_sizes and padded_sizes connect the modular witnesses to the original compiler. |
| SquareOccurrence.lean | Term, plug, live_compile, tuple and every_variable construct literal trees and verify all occurrences even for unsuccessful words. |
| SquareMix.lean | run_tuple proves the semantics of substitution, mix_bijective checks the inverse of the input transformation and project_onto gives every intermediate vector. |
| SquareDispersion.lean | count and disp count distinct images and maximise over all tables. count_bound, tuple_complete, tuple_failure and full_reduction implement both directions. mixer_full covers the positive example for the higher target. |
| SquareGrowth.lean | disp_mono, count_power and powers_infinite prove extension and direct powers. upper_from_cut and upper_sizes give the higher-target criterion. |
| SquareCertificate.lean | tuple_recovery proves any d coordinates determine the modular output. revised_certificate assembles the lower-target theorem. |
| CheckCertificate.lean | Checks the transitive axioms and prints the theorem signatures. |

The original chain is Cycle372Collision (marker), SquareGroups (quotients), SquareTerms (syntax), SquareSoundness and SquareWitness (directions), SquareReduction (equivalence) and SquareGap (padding and counts). PaperTriple preserves the earlier larger-signature construction and is built separately. The new results use the four-symbol compiler, not the larger-signature construction.

## Boundaries

The reduction is given by explicit Lean functions. The external undecidability theorem on finite quotients, computability-theoretic transfer, term-cut inequalities, the max-flow algorithm and polynomial running time are outside the machine proof. No general decision-problem encoding or complexity model is included. The separate affine result and other parts of the manuscript outside these reductions are not certified. The program does not read or validate a LaTeX manuscript.

## Verification evidence

* SOURCES.sha256 covers all Lean sources, the build configuration, the audit script and upstream notices.
* provenance.txt records the eight original checksums, the nine pinned dependency revisions and the SHA-256 hashes of the manuscript to which this release refers.
* lake-build.txt records the first clean build. verification.txt records a second run from a separate empty project build directory using verify.sh. Both reused compiled dependency libraries.
* The [one-page report](Lean-verification-1.1.0.pdf) supplies the digest of SOURCES.sha256. The Lean proofs are the machine-checkable certificate.
* See the [licensing terms](../LICENSE.md) and [upstream notice](upstream/NOTICE.md).

The file [fresh-verification.txt](fresh-verification.txt) is the historical eight-module build record for version 1.0.0. The [current build and audit](verification.txt) covers all fourteen modules. The files named term-bijectivity-replacement in [provenance.txt](provenance.txt) have the same bytes as the [paper PDF](../paper/square-term-bijectivity.pdf) and [source](../paper/square-term-bijectivity.tex) here.

## Source credits

Søren Riis developed the square argument interactively with Astra and Claude. The collision lemma, tagged-letter construction and finite-quotient equivalence belong to this project. The signed-word and presented-group bridge in `SquareGroups.lean` adapts selected results from `Core.lean` and `PresentationBridge.lean` in the development for the author's previous paper. The new square proof can be built directly from this folder.

For the adapted upstream material, copyright 2026 Søren Riis, the original [Apache-2.0 licence](upstream/LICENSE) and [attribution notice](upstream/NOTICE.md) are included. These upstream files describe the earlier distribution. [Earlier paper and verification scope](https://arxiv.org/html/2504.16265v4#S8) · [Earlier proof repository](https://github.com/SR123/term-coding-disequality-lean) · [Earlier archived verification](https://doi.org/10.5281/zenodo.22727895)
