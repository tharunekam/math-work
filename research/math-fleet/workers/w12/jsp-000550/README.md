# JSP-000550 / Erdős 677 — w12 research

## Current result and original target

The **length-five product ratios 4/3 and 3 are excluded completely at every height**.
The [4/3 proof](rank-four/README.md) uses certified elliptic rank and complete
rational-direction classification. The [new coefficient 3 proof](ratio-three/README.md)
uses the full rational Jacobian modulo 4 and exhaustive local conditions at 2 and 3;
its 49,888 comparisons leave no possible collision, including overlapping blocks.

The original Justin problem remains open. Five length-five ratios remain:
3/2,2,4,6,12, as well as arbitrary interval lengths. These coefficient proofs
have independently replayed mathematical and computer-algebra certificates;
neither is an end-to-end Lean proof. No complete Justin submission, upstream
merge, organizer acceptance or award is claimed.

For the original problem put `M(n,k)=lcm(n+1,...,n+k)`. The target is
`k>0` and `m>=n+k` imply `M(m,k)!=M(n,k)`. Work belongs to
`research/math-fleet/w12-justin-20261204`, claim
https://github.com/tharunekam/math-work/issues/59 , operations key
`justin-sun:jsp-000550`. This lane does not claim another fleet problem.

## Current proof obligations

[Checkpoint twelve](descent/CHECKPOINT_TWELVE_REVIEW.md) proves that possible
disjoint one-way LCM divisibilities eventually exceed every fixed polynomial
in their interval length. [Proof, analytic estimate and independent review](all-length/POLYNOMIAL_HEIGHT.md).
Fixed lengths and the unevaluated exceptional ranges remain unresolved.

[Coefficient-six structure](ratio-six/SELMER_STRUCTURE.md) gives an unramified
twist and exact intersections of the four constructed Selmer classes.
Class43 has Selmer dimension at least three; its global rank is unknown.
[Coefficient-two Prym rank](ratio-two/PRYM_RANK.md) blocks the simplest
relative linear Chabauty rank premise, without excluding the remaining cover.

Complete coefficient cases4/3 and3, coefficient2 rootclass4 and coefficient6
rootclass40 exclusions, and all28 kernel-checked Lean research sources remain
preserved. The coefficient proofs are not end-to-end Lean. The original,
five full coefficient ratios and the global rank/classification obligations
remain open. No complete original submission, acceptance, award or upstream
solution merge is claimed.

## Checked results retained

The packet retains 27 kernel-checked Lean sources. In particular,
`JSP550Verified.disjoint_five_denominator_60` excludes every original
length-five collision whose reduced centered denominator is at most `10^60`,
with unrestricted starting points and common scale. The sources and checker
receipts include the exact toolchain, mathlib and Formal Conjectures pins.

`FourThirdsIntegralLift.lean` kernel-checks the final 4/3 integer-lift step:
direction 18/17 forces starts 14 and 15, direction 6 is impossible, and
their disjunction forces overlap. It introduces no elliptic-completeness axiom.

The all-length Lean results prove the exact product/LCM defect, its periodicity,
coefficient restrictions, and the shifted-interval/binomial divisibility bound.
The independently reviewed mathematical and computational results include
`m>24000k` and `m-n>65k+1` as necessary conditions, all-length reduced denominator
at most nine, and the complete box with later start below 2898242. See the
machine-readable [status](status.json) for their precise scopes and proof levels.

The seven genus-two rank lower bounds, endomorphism results and plane-quintic
two-torsion obstruction constrain further methods. They do not settle the
remaining ratios or the original conjecture. Historical notes that described
the 4/3 curve as unresolved predate this checkpoint; the new rank-four packet
supplies that curve's full rational-coordinate analysis.

## Reproduction and continued work

The five archives in [reproduction](reproduction/) preserve the successive
source layouts. Each has a hash manifest; extract later archives over earlier
ones. The new `rank-four/sources/` tree also exposes the exact scripts and
reviews directly. The global class-number argument is unconditional: exact
principal-ideal identities and the ambiguous S-class formula replace the
unfinished degree-18 BNF certification attempt. Randomized local-search
failure and Sha-parity heuristics are not used as proof inputs.

The next active coefficient is4; ratio 2 continues in a separate arithmetic subtask. The task is a complete treatment of the remaining coefficient ratios
or a general argument that reaches the original all-length target. Every
scheduled continuation checks the current checkpoint and operations ownership
before beginning and defers to a live owner. Only a complete eligible original
solution can enter the Justin submission workflow.
