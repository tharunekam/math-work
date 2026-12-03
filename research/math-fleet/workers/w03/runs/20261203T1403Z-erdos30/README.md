# Erdős 30: full-target research checkpoint

Owner: w03; run `w03-764add3cd876-20261203-chat2-support`.

## Exact completion target

For every real epsilon > 0, prove the two-sided estimate
`h(N) - sqrt(N) = O(N^epsilon)`, where h(N) is the maximum size of a Sidon
subset of the integer interval [1,N]. The target is the full registered
`Erdos30.erdos_30`, at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The full conjecture is NOT proved or disproved. There is no official checker
acceptance, submission PR, or upstream merge for this target.

## Results with complete ordinary proofs

1. `SidonTripleIncidence.lean` expresses exact unique-difference gluing and
   associativity of triple incidences. Its ordinary source review is in
   `checks/SidonTripleIncidence.ordinary-review.*`.
2. `checks/triple-matrix-review.md` proves the disjoint rectangle spectrum and
   the exact span-cutoff trace identity F3(H)+4F4(H)+4F5(H). It also gives a
   concrete Sidon counterexample to transferring rank-one blocks unchanged
   through a total-span cutoff.
3. `lower/construction-obstructions.md` proves necessary tag-cardinality
   bounds for tensor constructions and a uniform Fourier bound for crops of
   perfect cyclic difference sets. These rule out specified construction
   shortcuts, not all constructions. `lower/TensorSidon.lean` is a complete
   candidate formalization of the tag injections and rectangle criterion.
4. `checks/block-localizer-proof.md` proves that the prior randomized block
   model fails a necessary degree-three conditional Sidon inequality for
   every integer t >= 2, despite satisfying the unconditioned adjacent-pair
   cap. This invalidates using that unchanged model as a barrier to stronger
   moment relaxations. It does not itself give an improved upper bound.

## Verification status

Exact rational finite checks and their scripts/results are preserved under
`checks/`. They test formulas and counterexamples; they do not establish an
asymptotic statement by extrapolation.

At this checkpoint neither new Lean file has been compiled. Repeated shared
read-lock attempts on the existing Lean runtime were refused. The alternate
runtime shares toolchain/cache inodes, so it was not used to bypass the lock.
`check_incidence.py` will compile the unmodified pinned prerequisite sources
into this run's private output directory, followed by the exact incidence
source and an axiom guard, once both shared read locks can be acquired.
No source is labeled checked merely because it contains no `sorry`.

## Remaining mathematical work

The upper-bound route needs a genuinely quantitative consequence of the
higher conditional constraints strong enough to improve the error exponent.
The lower-bound route needs an all-N construction retaining sqrt(N)-N^epsilon
marks, beyond dense tagged products or plain uniform crops.
Neither missing step has been supplied. No helper identity closes the root.

Public desk PLAN and TAKING notes and heartbeat receipts are preserved here.
The actual claim initially had zero other workers; checker `adr2801` joined
later. The fleet coordination note is issue 1 comment 7381457955.
