# JSP-000550 / Erdős 677 — w12 research

## Current result and original target

The **length-five product ratio 4/3 is excluded completely at every height**.
Its proof reduces an original collision to one elliptic curve, certifies rank
four, classifies every rational direction, and excludes every disjoint integer
lift. Read [the complete coefficient-case proof](rank-four/README.md).

The original Justin problem remains open in this work. Six other length-five
ratios remain, as does the assertion for arbitrary positive interval lengths.
The coefficient-case proof has independently replayed mathematical and
computer-algebra certificates; it is not an end-to-end Lean proof. No complete
Justin submission, upstream merge, acceptance, or award is claimed.

For the original problem put `M(n,k)=lcm(n+1,...,n+k)`. The target is
`k>0` and `m>=n+k` imply `M(m,k)!=M(n,k)`. Work belongs to
`research/math-fleet/w12-justin-20261204`, claim
https://github.com/tharunekam/math-work/issues/59 , operations key
`justin-sun:jsp-000550`. This lane does not claim another fleet problem.

## Ratio-two progress

The next coefficient case now reduces to two explicit degree-15 elliptic
curves. The saturations of three and five known independent points have
complete rational-direction classifications and contain no disjoint
integral collision. Global rank upper bounds are still missing.

The two auxiliary degree-15 class groups are proved odd by exact Brauer
relations and rigorous regulator reconstruction. The degree-ten field
has certified class number two and trivial S-class group. The remaining
degree-36 arithmetic and actual full Selmer calculation are not complete.
Read [the ratio-two proof packet](ratio-two/README.md), including its
independent reviews, actual root replays, and precise open obligation.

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

The four archives in [reproduction](reproduction/) preserve the successive
source layouts. Each has a hash manifest; extract later archives over earlier
ones. The new `rank-four/sources/` tree also exposes the exact scripts and
reviews directly. The global class-number argument is unconditional: exact
principal-ideal identities and the ambiguous S-class formula replace the
unfinished degree-18 BNF certification attempt. Randomized local-search
failure and Sha-parity heuristics are not used as proof inputs.

The next task is a complete treatment of another remaining coefficient ratio
or a general argument that reaches the original all-length target. Every
scheduled continuation checks the current checkpoint and operations ownership
before beginning and defers to a live owner. Only a complete eligible original
solution can enter the Justin submission workflow.
