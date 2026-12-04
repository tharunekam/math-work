# Erdos30: PDS modulus shifts, endpoint capacities, and the localization barrier

Date: 2026-12-04. Research lane: upstream_cleanup, supporting w38.

Status: ordinary proofs with exact checks on specified finite examples.
No root proof/disproof, historical novelty, Lean verification, or OMA acceptance
is claimed. The checks below are targeted examples, not expanded exhaustive ranges.

## 1. Setup and boundary-correct shift identity

Let A={0=a_0<...<a_(k-1)=D} be integer Sidon and a perfect difference set
modulo M0=k(k-1)+1=2m+1. Let S be its m positive differences and g=M0-D.
Exactly one of d,M0-d is in S for 1<=d<M0. In particular [1,g-1] is contained
in S, since the complementary differences exceed D.

Define b on all integers by b(t)=1 for t<=0, b(t)=1_S(t) for 1<=t<M0,
and b(t)=0 for t>=M0. Then b(M0-t)=1-b(t), including t=0,M0.
For s>=0, set M_s=M0+2s. For every 1<=d<M_s the directed cyclic multiplicity is

    R_s(d)=1+b(d)-b(d-2s).                            (1)

Indeed the two possible positive differences giving that residue are d
and M_s-d. On positive integers b agrees with 1_S, while
b(M_s-d)=b(M0-(d-2s))=1-b(d-2s).

Thus doubled classes are upward transitions and missing classes are downward
transitions under shift 2s. If P_s=|S intersect [1,2s]| and
I_s=|S intersect (S+2s)|, counting all upward transitions gives

    2*r_s=m-P_s-I_s.                                 (2)

An upward transition must end at d in S with d>2s and d-2s outside S.
This counts m-P_s-I_s residues, two per doubled antipodal class. Formula (2)
is valid for all s>=0; replacing P_s by 2s is permitted only when the prefix
is fully represented, for example 2s<g.

For s>0 and 2s<g, the number of runs of S along step-2s integer chains is

    m-I_s=2s+2*r_s.                                  (3)

Also C_s is contained in [g+2s,D], and H_s is contained in [g,D+2s], before
intersection with the chosen representative range [1,m+s].

## 2. An explicit lower-half orientation formula

Put B=[1,m] minus S. Then

    S=([1,m] minus B) union (M0-B).

If B is nonempty then min(B)=g. If g>m, counting forces g=m+1,D=m and B empty.
For every s>=1, C_s is the disjoint union of

    {b+2s : b in B, b+2s<=m, b+2s not in B},           (4a)
    {M0-c : b<c in B, b+c=M0-2s}.                     (4b)

The first classes are at most m and the second exceed m. To prove this,
split a pair of positive differences with sum M0+2s into short/long or
long/long according to whether they exceed m. Two short differences cannot
have that sum. A short a and a long M0-b give a=b+2s; two long differences
M0-b,M0-c give b+c=M0-2s.

Let b_e,b_o count the even and odd members of B, and delta=b_e-b_o. Summing
all positive shifts gives the exact finite total

    R := sum_{s>=1} r_s
       = inv_even(B)+inv_odd(B)+b_e*b_o
       = sum_{b in B} floor((m-b)/2) + (|B|-delta^2)/2. (5)

Here an inversion is a pair b in B<a not in B of the same parity.
Each inversion determines exactly one mixed shift in (4a). Each unordered
opposite-parity pair in B determines exactly one positive shift in (4b).
Counting the inversions by their lower elements gives the final expression.

If B is nonempty, put n=floor((m-g)/2)+1. The forced member g gives

    R>=n-delta when g is even,
    R>=n+delta when g is odd.                         (6)

For even g there are at least n-b_e inversions starting at g. Thus
R>=n-b_e+b_e*b_o=n-delta+b_o*(b_e-1)>=n-delta.
For odd g the same argument gives n+delta+b_e*(b_o-1).

If A has e even and o odd marks, the number of odd positive differences is
e*o. Counting the odd members of the two pieces of S gives

    delta=e*o-ceil(m/2).                              (7)

These are genuine lower bounds on total collision demand. They do not
force demand in a narrow band near half the varying modulus.

## 3. Endpoint position refines the good-carry capacity

Fix w>=1 and L=2w-1<=m, so the earlier good-carry definitions apply at every M_s. For an odd side pair P={x<y} with length u<=L and
sum sigma=x+y, a partner at a modulus M>M0 is possible only if

    sigma<D-g  or  sigma>D+g.                         (8)

A sum in the closed middle interval cannot be shifted by more than M0
and stay within the pair-sum range [0,2D]. Equality at either threshold
would give an M0 carry with a doubled endpoint, which perfection excludes.

Conversely each pair satisfying (8) gives a good positive-shift carry:
use Q={D,D} on the left or Q={0,0} on the right. The modulus is odd because
sigma is odd. Its only doubled class is in the last w classes because
the odd side length is at most 2w-1.

Consequently, if E_w is the number of eligible odd side pairs in (8),

    E_w <= sum_{s>=1} G_s(w).                         (9)

Every good carry uses exactly one such eligible odd side pair.

For a left pair put R_P=D-g-sigma. Partners Q must have right-end deficit
sum at most R_P and even length v<=L-u. For a right pair put
R_P=sigma-D-g; partners must have sum at most R_P and the same even-length
restriction. The weak inequality is harmless: equality would be the
excluded M0 carry. A fixed P,Q determines one modulus. Thus summing these
exact partner counts gives exactly sum_{s>=1}G_s(w), with no double count.

If n_P counts marks at distance at most R_P from the opposite endpoint,
a simple upper bound for the partner count is binomial(n_P+1,2).
Restricting pair parity, pair length, and pair sum improves this bound.

## 4. Exact targeted examples

For A={0,1,4,10,12,17}, M0=31,D=17,g=14:

- B={14,15}, delta=0, and R=1; the lower bound (6) is exactly 1.
- At w=7 there are seven short odd side pairs, but only {0,1} is eligible.
- Its endpoint budget is 2; the opposite endpoint region contains only 17.
- Its sole partner is {17,17}, at M=33.
- Hence the exact good-carry total and endpoint capacity both equal 1.

For A={0,2,10,24,25,29,36,42,45}, M0=73,D=45,g=28:

- B={28,30,31,33}, delta=0, R=12; bound (6) gives 5.
- The values r_s for s=1,...,8 are 2,3,2,1,1,2,1,0.
- At w=14 there are fourteen short odd pairs, but only {36,45} and {42,45}
  are eligible. Their sums are 81 and 87; their endpoint budgets are 8 and 14.
- The opposite endpoint regions contain {0,2} and {0,2,10}.
  The simple pair capacities total 3+6=9; the exact partner counts are 3+5=8.
- The partners of {36,45} are {0,0},{0,2},{2,2}, at M=81,79,77.
- The partners of {42,45} are {0,0},{0,2},{0,10},{2,2},{2,10},
  at M=87,85,77,83,75.
- At w=1, the unique odd side is {24,25}, whose sum 49 lies in (17,73).
  Therefore G_s(1)=0 for every s>=0.

The small example A={0,2,6}, M0=7,g=1 has B={1,3}, delta=-2, and R=0.
It verifies that the parity term in (6) cannot simply be discarded.

## 5. What the localization argument does and does not prove

If L<g, all w odd differences up to L exist. A noneligible pair of length
at most L has both endpoints in a central interval of length g+L.
If that interval has t marks, at most t^2/4 pairs have odd differences.
Therefore

    E_w >= w-t^2/4.                                  (10)

Combining only this inequality with the leading local Sidon bound
t^2<=g+L+positive lower-order error gives no positive lower demand for
w<=g/2. The leading terms cancel at the critical scale w approximately g/2.
This describes a limitation of these estimates, not an actual Sidon
counterexample or a proof that a stronger argument cannot work.

Under the stronger hypothetical condition E_w=0, cells of length L wholly
outside the central midpoint band of width g must be monochromatic:
an opposite-parity pair in such a cell would be a short eligible side.
Cells meeting the band may use both parities. There are at most
(D+g)/L+O(1) effective color cells. Uniqueness of even differences at most L
gives sum binomial(n_i,2)<=floor(L/2), hence

    k^2 <= ((D+g)/L+O(1))*(L+k).                       (11)

Since D+g=M0 is approximately k^2, the leading terms balance again.
Equal occupancy of these effective color cells fits this selected counting
relaxation. It is NOT an actual Sidon construction, a full moment witness,
or a realization of all cross-cell localization constraints. Those omitted
cross-cell constraints are a possible place for a stronger argument.

The remaining task is to obtain substantially stronger information about
short-difference midpoint locations or compatible shared four-point
supports. Neither total r_s nor the endpoint capacity alone closes it.

## 6. Verification provenance

Three scripts were executed in memory with Python and each exited zero:

- pds_shift_verifier.py: the fixed Singer73 ruler, s=0,...,14, checking the
  full residue identity, exact prefix correction, and finite good-carry data.
- pds_orientation_verifier.py: the three fixed examples above, checking the
  decomposition (4), exact sum (5), mark-parity relation (7), and lower bound (6).
- pds_endpoint_verifier.py: only the fixed Singer31 and Singer73 rulers,
  at w=floor(g/2), checking eligibility, exact partner lists, and equality
  with direct carry counts across every nonzero relevant positive shift.

The accompanying receipt preserves exact executed source, command, stdout,
and exit status separately from the earlier exhaustive all-modulus receipt.
No exhaustive search range was expanded for these targeted claims.
