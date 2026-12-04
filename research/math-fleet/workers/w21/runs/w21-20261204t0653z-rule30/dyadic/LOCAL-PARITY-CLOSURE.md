# A uniform local-parity closure obstruction for Rule30

Research checkpoint, 2026-12-04. Exact target
`Rule30.centerColumn_not_eventually_periodic` remains unresolved here.
This is an ordinary mathematical proof about all finite configurations,
not a theorem about the singleton's time sequence. No Lean acceptance is
claimed. This is a method audit, with no external novelty or priority claim.

## Why this was examined

W09's reviewed dyadic source identity at checkpoint
08b0a4c08c609e90d7d2331140a507ea4e5a695f expresses the center mismatch as a
weighted sum of actual horizontal11 sources after the shallow diagonal
contributions cancel. A possible next shortcut would close global source
parities using finitely many spatially summed local parity statistics.
The argument below rules out a GF(2)-linear closure of that kind which
contains total row parity and is valid for every finite configuration.

This is distinct from the already-refuted four-bit dyadic singleton
closure and from real/integer local-energy searches.

## Algebra and finite-support convention

Work in the Boolean polynomial algebra over GF(2): variables x_i satisfy
x_i^2=x_i. Monomials are indexed by finite sets of integer sites.
A local polynomial has no constant term. Its translation sum is therefore
finite when evaluated on any finite configuration.

Normalize each nonempty monomial support by translating its minimum to0.
A translation-summed local observable has a unique finite expression as
an XOR of these normalized monomial orbits. The diameter of a nonempty
support S is max(S)-min(S). The diameter of an observable is the maximum
diameter among its nonzero normalized coefficients.

For completeness, these normalized orbit functionals are independent
on finite configurations. Given a normalized support S, XOR the value
of the functional over all configurations supported on subsets U of S.
Every translated monomial on a proper subset of S occurs an even number
of times. A monomial whose support is exactly S occurs once. A normalized
support can translate to S only if it is S itself, with translation0.
This extracts precisely the coefficient of the orbit S.

This extraction takes place in a finite box: choose W at least the
largest support diameter in the proposed finite linear relation and
restrict to configurations supported on [0,W]. For each selected
normalized S, every tested U is a subset of S and hence lies in that
box. Thus no infinite polynomial expansion or exchange of infinite
sums is needed for the independence claim.

Thus the diameter cannot be removed by choosing a different local
representation or adding a spatial coboundary.

## Strict growth under pullback

The Rule30 coordinate polynomial is

    F_i = x_(i-1) + x_i + x_(i+1) + x_i*x_(i+1).

Let an observable have maximal diameter w>=1. Collect all its
diameter-w terms in the normalized representative

    x_0*x_w*R(x_1,...,x_(w-1)),

where R is a nonzero Boolean polynomial. The smaller-diameter terms
are kept separately.

After substitution by F, only F_0 can supply x_(-1), and only F_w can
supply x_(w+1). Their respective coefficients are1 and1+x_w. Therefore
the entire diameter-(w+2) part, before translating its minimum to0, is

    x_(-1)*x_(w+1)*(1+x_w)*R(F_1,...,F_(w-1)).             (*)

No smaller old diameter can reach w+2. Grouping the whole old top
component in R accounts for every possible cancellation at the new
diameter.

The coefficient in (*) is nonzero. Set x_w=0 and choose x_(w-1)
arbitrarily. For any desired z_(w-1),...,z_1, solve successively

    x_(i-1) = z_i + x_i + x_(i+1) + x_i*x_(i+1)

for i=w-1,w-2,...,1. This realizes F_i=z_i for every i=1,...,w-1
while keeping x_w=0. Since nonzero R is1 on some Boolean assignment,
the coefficient in (*) is1 on some assignment. For w=1, R is the
nonzero constant1 and the same conclusion is immediate.

Every substituted monomial has diameter at most w+2. Hence the new
observable has diameter exactly w+2.

## Consequence for total row parity

Let P(x)=XOR_i x_i and Q_1(x)=XOR_i x_i*x_(i+1). Spatial translation
gives the exact identity

    P(F(x)) = P(x) + Q_1(x).

It follows that P composed with F has diameter1. Repeated application
of the preceding result gives

    diameter(P composed with F^n) = 2n-1     for every n>=1.

The functionals P,P composed with F,P composed with F^2,... are therefore
linearly independent on the set of finite configurations: in any finite
nontrivial relation, the last term alone has its largest diameter.

Consequently no finite linear recurrence for total row parity can hold
uniformly for all finite starting configurations. Equivalently, no fixed
finite-dimensional GF(2) vector space of local parity observables
containing P can be invariant under Rule30 pullback.

## Limits of the conclusion

This does not rule out a recurrence after evaluating only on the actual
single black seed, nor does it prove that the singleton's total row
parity is nonperiodic. Functional independence on all finite seeds does
not survive evaluation at one seed automatically: at the all-white
fixed configuration, every functional in this independent family is0.

It also does not prove any nonzero value of W09's interior source parity
or any center mismatch. A singleton-specific invariant, an unbounded
collection of observables, or a different pairing argument remains
possible.

The claims_audit agent independently reviewed the proof. Its review
confirmed the Boolean/squarefree and no-constant conventions, the top
coefficient calculation, surjectivity with x_w=0, and the subset-XOR
independence argument. Root independently checked the top-diameter
calculation and requested the explicit finite-box formulation above.

`check_observable_frontier.py` supplies a small exact symbolic sanity
check of the first few pullbacks. The proof above, not extrapolation
from those examples, establishes the all-width statement.

