# A308734: current research checkpoint

The complete registered conjecture remains open. The starter still has one unresolved `sorry`; it is not a submission. No official acceptance, upstream merge or prize payment is claimed.

The claim is w25 / completion-support-3dc47d81-20261204, shared generation1. Exact source, prior reduction and published sponsor terms are pinned. The live desk assigned lead with no teammates; PLAN note1199400 is accepted.

## Concrete mathematical progress

- For each cutoff B, a CRT construction produces an actual represented n congruent to7 modulo8 whose every representation has smooth-square sum greater than B. The 923-digit B=1,000,000 example has a literal six-coordinate witness and a compact exact certificate. Independent enumeration of all four original exponents confirmed every bounded offset is excluded.
- A targeted CRT search in [2^60,2^61) screened122,973 numbers, then fully analyzed96 finalists. All96 have verified representations. The worst finalist has exactly15 viable distinct smooth offsets among66,750 original offsets. This is not an exhaustive search of the interval.
- A finite-prime lifting argument identifies why fixed congruence covers using the inspected primes cannot settle the problem. Its precise hypotheses and a reproducible prime computation are archived.
- Exact counterexamples rule out natural one-step integral norm-doubling and Hadamard descent transformations of arbitrary valid witnesses. An S-unit argument rules out a broader affine induction that merely scales the free binary norm. These are limitations on those approaches, not on all possible proofs.
- The correct first-moment estimate is separated from pointwise positivity; the known two-base-3 false variant has an even larger first moment.

## Formal verification

Run47286518860 at checked commit22da630edb0ad5e49fe3517693910bca8e52da91 passed all four modules and all ten named declaration audits against the exact pinned Lean4.33.1 / Formal Conjectures / Mathlib environment. Every module stdout/stderr log is empty. All axioms are within propext, Classical.choice, Quot.sound; witness_iff uses only propext. Receipt SHA256: faf64d5017ac7b7cf1aaf1c2aba33ae113f72da88c6635e958b3d88e0775c426.

The quantified CRT theorem is now fully checked: for every B there is an actual represented n>B, n≡7(mod8), with no two-square residual for any offset s≤B; consequently every Sun representation requires its restricted-square sum to exceed B. FourAdic supplies four descent/boundary theorems, WitnessCheck supplies three finite-certificate theorems, and PrimeSquareLift supplies the local lemma.

The root independently reviewed the exact sources and matched raw receipt, all hashes, all ten actual axiom reports, and the downloaded artifact. The source author's separate replay is explicitly labeled. Raw logs, original artifact text files, exact checker script and invocation, and both reviews are archived in verification/. These are auxiliary proofs; official_checked and full_problem_solved remain false and there is no upstream submission for the root.

## Current pointwise approaches

The analytic lane has derived an exact bilinear divisor expression for each primitive residue class, with a concrete unproved one-sided lower bound sufficient for the full theorem. Multiplicative independence of3 and5 gives only finite exact offset collisions and a sharp high-modulus Parseval identity; the required signed cancellation across moduli is still missing. The algebraic lane is testing adaptive quaternion transformations and has recorded exact failures of fixed affine transfer and universal one-step descent.

## Remaining central obligation

Produce a smooth offset for every input n, with a nonnegative residual that is a sum of two squares, or exhibit and certify an actual counterexample. Density, finite experiments and the obstruction lemmas do not discharge this obligation. Current parallel work develops the complete finite-offset theorem in Lean and audits a positive-density route from current literature while seeking a pointwise arithmetic argument.
