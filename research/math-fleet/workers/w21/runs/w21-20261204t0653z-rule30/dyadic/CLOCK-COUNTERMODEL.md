# All diagonal clocks and the linear source identities leave the center tail free

**Scope.** This is a rigorous countermodel to a proposed *proof method*.
It is not a counterexample to Rule30, does not describe its actual
singleton interior parity, and is not an upstream proof submission.
No Lean verification or external priority is claimed.

## The actual input and the relaxed problem

Write x(t,p) for the genuine singleton Rule30 history, c(t)=x(t,0),
S for Rule150, and b(t,p)=x(t,p)x(t,p+1), all over GF(2). The exact
equation is x(t+1)=Sx(t)+b(t). W09's dyadic derivation at checkpoint
08b0a4c08c609e90d7d2331140a507ea4e5a695f, file
w09/dyadic-symbolic/v1/DYADIC-SOURCE-PROOFS.md in the cached source map,
uses two period bounds:

* R_j(t)=x(t,t-j) is periodic with period 2^j from t=0.
* D_j(t)=x(t,j-t) is periodic with period 2^j from t=2^j-1.

The underlying clock and Duhamel theorems are credited to the sponsor
sources in W09's note. The question here is whether those periods,
finite seed/support, and the *linear* forced-evolution identities can
force a nonzero interior parity. They cannot. We keep every stated
period and onset, but not the exact period table for every deep
diagonal and not the genuine nonlinear source equation.

## Strong countermodel: prescribe an arbitrary tail

Fix any N>=3. For each j>=N pick an arbitrary bit d_j. Define a
perturbation h(t,p) by taking j=t-p. Its value is d_j if j>=N
and t is congruent to j modulo 2^j, and is zero otherwise.

There is a unique candidate j at a given spacetime cell. Since
0<=j<2^j, a pulse has t=j+n 2^j for some n>=0. In particular
t>=j and p=t-j>=0. At each actual natural age t there are only
finitely many candidates N<=j<=t. Thus h is a well-defined field,
vanishes for all t<N, and has support 0<=p<=t-N when nonzero.

Set x'=x+h, and define b'(t)=x'(t+1)+Sx'(t). This retains the exact
single black seed, finite support |p|<=t, and every forced Rule150 /
Duhamel identity. To check the source support, write g=b'+b. Then

    g(t,p) = h(t+1,p)+h(t,p-1)+h(t,p)+h(t,p+1).

If t<N-1 all four terms vanish; otherwise g can be nonzero only at
-1<=p<=t+1-N. For N>=3 this lies within [-t,t-1], which is the support
bound of an actual horizontal11 field. Both state-edge strips of depth
<N are unchanged. Both source-edge strips of depth <N-1 are unchanged.
This does not claim equality of deep source values with true products.

**Right clocks.** On right depth j, the added sequence is exactly d_j
times the indicator of t=j mod 2^j, or zero if j<N. It is periodic with
period 2^j from age0. Adding it preserves the stated pure clock of x.

**Left clocks.** If a pulse occurs on left depth ell=t+p, then
ell=2t-j>=t, ell>=j>=N. Since ell>=3, 2^ell-1>ell>=t. Hence the
perturbation vanishes at every time on the original clock tail
t>=2^ell-1. The entire left clock tail, including its actual values
rather than merely its period, is unchanged.

**Center.** At p=0 the candidate index is uniquely j=t, and the
congruence is automatic. Therefore h(t,0)=d_t for every t>=N.
Choose d_t=c(t)+a_t to prescribe any desired tail a_t. For an explicit
nontrivial example choose d_N=1 and d_t=c(t) for t>N. The row at ageN
then differs from the actual row, while the modified center is
identically zero from N+1 onward. The modified history is provably not
a genuine Rule30 trajectory: otherwise determinism and the same
singleton seed would imply x'=x at every age, contradicting the
alteration at N. Equivalently the nonlinear equality
b'(t,p)=x'(t,p)x'(t,p+1) must fail somewhere.

## Why W09's shallow source cancellations survive

At right source depth j>=0, the definition of b' gives the sum

    R'_(j+1)(t+1)+R'_(j+1)(t)+R'_j(t)+R'_(j-1)(t).

Use zero for negative depths by support. This has period 2^(j+1)
from age0. At left source depth j the analogous formula uses
D'_(j+1)(t+1), D'_(j-1)(t), D'_j(t), D'_(j+1)(t); it is periodic
with period 2^(j+1) from age 2^(j+1)-1. The rightmost source vanishes
by the support bound verified above.

Those source-amplitude periods are precisely what W09's finite
geometric kernel calculation requires for its shallow edge terms.
For H=2^k, m divisible by4 with even binary popcount, and any
0<=r<H, each of the first k source diagonals on either side still has
zero weighted parity separately. This invokes the algebraic proof in
W09's checkpoint; it does not call the modified source a horizontal11
field. The homogeneous center bridge also survives because it uses
only finite support and the Rule150 kernel.

Consequently the complete relaxed model can obey the stated clock
bounds and all those cancellations, yet have an eventually zero center
and hence zero residual parity for every sufficiently late tested
block. The true orbital product condition is essential to any argument
that rules this out. Exact values or further nonlinear recurrences on
deep diagonals would also add information absent from this relaxed
model.

The independent claims_audit agent reviewed the pulse-train support,
right phase masks, left onset inequality, source support and preservation
of shallow strips for an arbitrary finite selected set of depths. The
extension to all j>=N is locally finite: at each given t only j<=t can
contribute, as shown above. It introduces no infinite sum at any cell.

## A simpler independent check: residual control in one terminal slab

For fixed H>=1,m>=2 set s_r=H+r, U_r=(m+1)H+r, r=0,...,H-1.
Perturb a free forcing field at position0 and times tau_j=U_j-1 by e_j.
All tau_j exceed every starting age s_r. The source at tau_j contributes
to the r-th residual precisely when j<=r, with weight K_(r-j)(0)=1
(the center coefficient of every Rule150 kernel is1). Hence

    delta residual_r = XOR_(j<=r) e_j.

This map is invertible: e_0=d_0 and e_j=d_j+d_(j-1) give any requested
residual word d. Finite propagation leaves both moving-edge strips of
depth<tau_0+1 unchanged. This one-slab argument alone does not preserve
all deep clock periods; the previous pulse-train construction does.
The independent claims_audit agent reviewed these time and support
indices for the one-slab argument.

## Remaining obligation

Use the actual nonlinear relation b(t,p)=x(t,p)x(t,p+1) to force some
odd interior residual on arbitrarily late scales for each required
period multiplier, or give a different actual-orbit construction.
Neither unrestricted forcing, known edge periods, nor generic
translation-summed local parity closure provides that step.

