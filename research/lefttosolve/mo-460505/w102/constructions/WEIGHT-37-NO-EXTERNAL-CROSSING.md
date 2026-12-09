# No weight-37 solid with an external crossing host

Scope: regular F3^7 translation witnesses at (2187,3,27). Not unrestricted existence. Inputs: WEIGHT-37-SOLID-OVOID.md, WEIGHT-37-NO-TWO-TANGENT-HOSTS.md, WEIGHT-37-QUADRATIC-FOOTPRINT-COLORING.md (9afcb7ab6a45c6812c007f2d0122267b618cb428), SATURATED-SOLID-EXTERIOR.md and NO-WEIGHT-38-TANGENT-MARGINALS.md.

**Theorem.** The b=14,c=95,d=0 case with thirteen secants and one external crossing line is impossible. The only remaining weight-37 solid types are fourteen secants and two nonshort singleton hosts, or fifteen secants and three disjoint hosts.

Suppose U has this external crossing type. Its ten shorts form the ovoid O. Every host except the unique external crossing host H0 contains at least one short of U: the thirteen secants and external line cover all thirty nonshort points of U. There is exactly one five-space E containing U and H0, hence exactly one exceptional exterior slice. In each of the other twelve slices, the weight and crossing count satisfy M<=6 and 2h<=3(6-M) by the previous clean-slice theorem. Its proof uses only the hosts through points in the slice, so H0, which meets no other exterior slice, does not affect those arguments.

## Pair capacity with one exceptional host

For an exterior short t in the exceptional slice, write r_t=1 if t is on H0 and 0 otherwise, and k_t for its number of secant-crossing hosts. Each of its other 1+3w(t)-r_t hosts contains one internal short, with the k_t secant hosts each supplying one extra. Distinct hosts through t consume disjoint internal short sets. Thus the number of missing internal short labels is exactly 9-3w(t)+r_t-k_t; in particular w(t)<=3.

For distinct exterior shorts t,u, their difference direction is nonshort. The six collision clauses of SATURATED-SOLID-EXTERIOR.md apply without change: all six slots on each side are distinct, and a collision with both pairs hosted forces a common host containing two internal shorts, necessarily a secant-crossing host. There is at most one common host; if there is one, it waives at most two clauses and contributes at least one to each of k_t,k_u. If there is none, all six clauses require a missing slot. In either case
    6 <= (9-3w(t)+r_t-k_t)+(9-3w(u)+r_u-k_u)+2*epsilon
    3(w(t)+w(u)) <= 12+r_t+r_u <= 14,
where epsilon is 1 if a common secant host exists and 0 otherwise, and k_t+k_u>=2*epsilon. Consequently any pair of distinct exterior shorts has weight sum at most four. This permits any number of weight-two points in the relaxed census, or one weight-three point and all others weight one. It does not use the earlier at-most-two-extra-units bound.

Write e for the number of positive exterior weights, M their sum. The established five-space incidence bound gives n(E)<=113-2W(E)-a, where a is the number of contained hosts. Since W(E)=37+M and n(E)>=10+e, we have e+2M<=29. In particular e<=9 and M<=13 (or <=12 by w<=3); the audit includes the full relaxed range through 13. Positive support is an affine cap with all pair differences nonshort.

## Tangent marginals with an external plane

Let h include the external crossing plane in the slice. Every other crossing is a secant; singleton lines all have short directions. The external direction line belongs to exactly two tangent planes of O. Indeed each of its four nonshort points belongs to four tangent planes: the counts of planes meeting O in 1 and 4 through a nonshort satisfy y+x=13 and y+4x=40. Counting tangent-plane incidences on the external line gives 16=10+3t, whence t=2.

In the notation of WEIGHT-37-NO-TWO-TANGENT-HOSTS.md the marginal derivation still gives L_s>=M-3h_s-3 min_j M_s(j), and the sum of h_s is now two. Thus
    h-2 <= 9-3M+T,
where T is the sum of the ten minimum tangent-bin weights. Since h>=1, an admissible slice requires 11-3M+T>=1.

## Relaxed exact census and global contradiction

Translate one positive support point to zero when nonempty. This preserves the score, cap constraints and weights. We deliberately ignore all positional restrictions involving the external affine plane. Enumerate every cap of size e<=9 containing zero with nonshort pair differences and no affine collinear triples; enumerate every assignment of weights in {1,2,3}, pair sums <=4, e+2M<=29. Empty support also included. Two independent executed implementations (C++ bitsets and JavaScript vector-list recursion) agree on all counts for candidates with 11-3M+T>=1. The JavaScript audit additionally records the full maximum scores.
| M | maximum T | viable weighted supports fixed at zero | max 2(h-2)+3(M-6) |
|---:|---:|---:|---:|
|0|0|1|0|
|1|0|1|-3|
|2|0|61|-6|
|3|2|1441|-5|
|4|4|16800|-4|
|5|6|43320|-3|
|6|9|9960|0|
|7|10|0|none|
|8|12|0|none|
|9|13|0|none|
|10|15|0|none|
|11|15|0|none|
|12,13|none|0|none|

Here the final column uses the upper bound h=11-3M+T. Thus even the exceptional slice satisfies M<=6 and 2(h-2)<=3(6-M). Summing with the clean-slice inequality in the other twelve slices gives
    24 = 2(14-2) <= 3(13*6-(108-37)) = 21,
a contradiction.

The executed JS source ovoid-single-exception.mjs is archived at 1e934656c96a77588c2e40342e8950dc903886a5, blob abaed1c71b69a526bf2b62932c20bd9918f3899e, and exact content read-back succeeded. The independent C++ bitset run exited zero and agrees on every viable row. No constructive reservation changed. The two remaining weight-37 types are not excluded here. No Lean-kernel acceptance, root solution or upstream submission is claimed.
