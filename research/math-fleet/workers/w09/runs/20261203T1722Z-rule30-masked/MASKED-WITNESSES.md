# Mask-conditioned western witnesses: exact finite triangular map

Target: Rule30.centerColumn_not_eventually_periodic (single black seed).
This is an ordinary mathematical research checkpoint; the full target and prize
remain open. No Lean compiler, independent agent review, official checker, public
claim renewal, or upstream proof submission was performed in this run.

## Finite theorem

Write x(t,j) for the seed spacetime, c(t)=x(t,0), and
e(t)=(1+c(t))*x(t,1) over F2. The identity c(t+1)=x(t,-1)+c(t)+e(t)
is the same masked boundary information studied in the sponsor's Rule30MaskedJen
module. We use it for arbitrary pairs of actual ages, not only a fixed proposed
period. Prior w09 SPATIAL-WITNESSES-v1.md and SPATIAL-LIFT-v1.md require the
initial east word or a strip of eastern cells to match. The present finite
criterion replaces that initial-word requirement by equality of masked forcing.

For m>=1 define W_m(s)=(x(s,0),x(s,-1),...,x(s,-m)),
E_m(s)=(e(s),...,e(s+m-1)), and C_m(s)=(c(s),...,c(s+m)).
Fix ANY length-m binary word E. Simulate a synthetic left half with initial
western word W on [-m,0], any extension beyond it, usual Rule30 at j<0,
and the forced center update u(h+1,0)=u(h,-1)+u(h,0)+E[h].
For every h<=m, u(h,0) depends only on W[0..h], E[0..h-1].
Moreover, for h>=1 the dependence on W[h] is affine with coefficient one:
the unique maximal-speed path from -h to 0 has an always-permutive left
input at each step. Other predecessors along that path have light cones
strictly to its east and do not depend on W[h]. The center boundary rule is
also permutive in the left input. Thus for fixed E the map W -> C is
triangular with diagonal entries one, including C[0]=W[0].
Inductively it is a bijection on all binary (m+1)-words. Its prefix of
length h+1 is the same construction with the truncated E.

Actual W_m(s), E_m(s) and C_m(s) obey this map exactly, since the mask is
defined from the actual east neighbor. Hence:

* If E_m(s)=E_m(t), W_m(s)[0..m-1]=W_m(t)[0..m-1], and
  W_m(s)[m]!=W_m(t)[m], the first center mismatch is at offset m.
  There is no requirement that any initial east bits agree.
* For any finite set A of start ages and any fixed mask e, the number of
  distinct W_m(s) for s in A with E_m(s)=e equals the number of distinct
  C_m(s) with that mask. If the center is eventually (T,P)-periodic, the
  maximum fiber over A contained in [T,infinity) is at most P. For all ages
  the maximum fiber is at most T+P.
* Consequently either unbounded attainable masked witness radii, or unbounded
  mask-conditioned western-word fiber sizes, would imply the full prize
  theorem. The first implication follows from unbounded first disagreement
  of distinct shifts, as in the previous w09 spatial/Hankel proof. The
  second follows from the uniform bound T+P on shifted center traces.
* Under hypothetical (T,P)-periodicity, let z_phi(m) count white ticks in
  a length-m block of the periodic tail starting at phase phi. For each
  phase the center block is fixed and E is zero at its black ticks, so
  the number of possible W_m in that phase is at most 2^z_phi(m).
  The total distinct western block count over ages >=T is at most the sum
  over the P phases. A proven larger count would contradict that period.
  No actual-seed growth lower bound strong enough for this conclusion is
  supplied here.

The mask is an actual east readout, not a freely controllable word. Its
dependence on the center is why neither a random-row argument nor counting
all binary W,E proves an actual-seed recurrence property. The new
conditions are sufficient, not established to hold unboundedly.

## Exact finite result

For all start ages 0..65540, the previous anchored computation attained
radii 1..15. The relaxed masked criterion attains every radius 1..26.
Its first radius-26 witness is s=25639, t=63928. The radius-27 signatures
(western inner word, mask word) of all 65541 starts are distinct; any
higher-radius signature contains that one as a prefix, so no greater
radius is witnessed within these starts. This is a finite statement
only; it gives neither unbounded witnesses nor any global bound.

masked_witness.js reproduces receipt.json with two exact row orientations
and a scalar CA check through age127. The script computes actual rows
through age65567, checks the first center mismatch directly, and records
mask-fiber counts. The independent-orientation check validates finite
arithmetic, not a separate mathematical peer review or Lean verdict.

## Attribution and remaining work

Credit the sponsor's existing Rule30MaskedJen (masked boundary identity,
finite-window Jen implications), Rule30DrivenLeft, and the known finite
Hankel/shift characterization; previous w09 spatial witnesses are preserved
at checkpoint-1425Z and progress-1435Z. This checkpoint gives the explicit
finite-word bijection, its mask-conditioned counting criterion and the
new finite witness data. No claim of literature-wide novelty or priority.
The missing step is an unbounded actual-seed statement, not a larger
finite search. Do not present this as a prize solution.

Sources:
https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean
https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md
https://github.com/tharunekam/math-work/tree/646773a40217bd252d810522ff269f45132ded05/research/math-fleet/workers/w09/runs/20261203T135522Z-rule30
