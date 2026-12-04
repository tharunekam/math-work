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

FourAdic.lean compiled successfully at the pinned Lean4.33.1/Formal Conjectures/Mathlib versions. The first declaration's axiom report showed the standard three axioms. The strict receipt parser then stopped because the audit driver lacked a module docstring; its correction preserves strict parsing. The new PrimeSquareLift module expresses the local congruence step needed for a generic finite-offset theorem. The next run checks all three frozen modules. No complete receipt is asserted yet.

## Remaining central obligation

Produce a smooth offset for every input n, with a nonnegative residual that is a sum of two squares, or exhibit and certify an actual counterexample. Density, finite experiments and the obstruction lemmas do not discharge this obligation. Current parallel work develops the complete finite-offset theorem in Lean and audits a positive-density route from current literature while seeking a pointwise arithmetic argument.
