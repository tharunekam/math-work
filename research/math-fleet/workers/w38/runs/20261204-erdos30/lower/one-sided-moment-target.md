# The sufficient target is a lower-tail eighth moment

Status: exact scalar moment analysis and an integer histogram countermodel.
The histogram is not claimed to arise from a Singer orbit, a projective-plane
point set, or a cyclic window-count function. This note identifies what a
proposed inverse argument must actually prove; it does not settle that question.

## 1. A weaker sufficient analytic target

The long-arc argument in `window-moment-reduction.md` uses only windows whose
counts are below their mean. Consequently its conclusion is unchanged if the
absolute centered moment is replaced by

    M^-_(2j) = (1/v) sum_t (mu-Z(t,L))_+^(2j),

where x_+=max(x,0). In particular, the bound M^-_8=O(r^4), uniform over every
unit Singer multiplier at L=floor(theta*q*r), would exclude the required long
sparse arcs for r=floor(q^a), 1/5<a<1/4, and any fixed 1<theta<2.

Controlling the full eighth moment would also suffice, but it imposes additional
upper-tail control that this argument does not use. A large eighth moment need
not be caused by rich lines or concentration on subfield grids.

## 2. An exact histogram with a large negative eighth moment and no rich tail

Take an even integer r>=16 and an integer q>=16r^2. Put

    v=q^2+q+1,  n=q+1,  m=3r/2,  d=r/2,  L=mq,
    mu=nL/v=m-m/v,
    b=qr/2+1,
    a=ceil(sqrt(3r)).

We construct v nonnegative integer values Z with the exact first two moments
of an L-window in a perfect difference set with Singer parameters:

    sum Z = nL,
    sum Z(Z-1) = L(L-1).                                    (1)

At least b values will equal r. All other values lie within O(sqrt(r)) of mu,
and no value exceeds m+a <= mu+2sqrt(r)+1.

It is convenient to use deviations e=Z-m. From (1), the required deviation
sum and squared-deviation sum are

    sum e = -m,
    sum e^2 = V := mq^2-m^2q+m^2.

Start with the following values and multiplicities:

| Deviation e | Multiplicity |
| ---: | ---: |
| -d | b |
| +1 | bd |
| -1 | m |

These give sum e=-m and squared-deviation sum

    V_0=b*d*(d+1)+m.

The integer V-V_0 is nonnegative and even. Define

    R=(V-V_0)/2,  t=floor(R/a^2),  u=R-a^2*t.

Add t copies each of deviations +a and -a, and u copies each of deviations +1
and -1. Add zeros until the total multiplicity is v. The two desired deviation
identities, and therefore (1), now hold exactly.

Here is a check that all multiplicities are legitimate. For r>=16,
3r<=a^2<=4r and a<=d. Also V<=mq^2, so 2t<=q^2/2, and 2u<8r. Since
b(d+1)<=qr^2/2+r<=q^2/32+r, the nonzero deviations occupy at most
17q^2/32+11r<v places. Finally, q>=16r^2 implies q>=2m, so
V>=mq^2/2; whereas V_0<=qr^3/4+r^2<=rq^2/32. Thus V>=V_0.
The parity assertion follows from V congruent to m modulo 2 and the evenness of
d(d+1). The construction uses only integers.

Since a<=d, all histogram values lie in [r,2r]. The only values farther than
O(sqrt(r)) below the mean are the designated b entries at r. There are no
correspondingly large positive deviations.

## 3. Moment sizes and the precise degree-six obstruction

Write M_(2j) for the absolute centered 2j-th moment of this histogram. Since
b/v<=r/q and every other entry differs from mu by at most 3sqrt(r),

    M_(2j) <= 9^j r^j + r^(2j+1)/q.                         (2)

If r^4<=q, this gives M_2=O(r), M_4=O(r^2), and M_6=O(r^3), with absolute
constants. The exact variance in (1) is, as before,

    M_2 = qL(v-L)/v^2.

On the other hand, b/v>=r/(4q) and mu-r>=r/4. Thus

    M^-_8 >= r^9/(4^9 q).                                  (3)

For any sequence with r^4/q tending to zero and r^5/q tending to infinity,
the first three even moments have the expected Gaussian orders, while
M^-_8/r^4 tends to infinity. A concrete choice is

    q=2^(32h),   r=2^(7h),   h=1,2,3,... .

Then r^4/q=2^(-4h) tends to zero and r^5/q=2^(3h) tends to infinity. This lies
strictly inside 1/5<a=7/32<1/4, the useful overlap of the eighth-moment and
rigidity ranges. The b=qr/2+1 deficient entries also match the number of
subwindows furnished by an arc of length 2qr when L=3qr/2.

## 4. Implication for the next inverse step

The construction rules out deducing the needed conclusion from the exact first
two moment identities plus Gaussian-order control through degree six alone.
It also shows why a generic assertion that a large eighth moment forces very
rich lines cannot follow from those data: in this model the entire large
eighth-moment contribution comes from a deficient tail, while the upper tail
stays within O(sqrt(r)) of the mean.

The orbit/grid exclusion remains a valid structural lemma. To turn it into a
proof of the lower-tail estimate requires an additional theorem that really
uses the consecutive Singer orbit, and that addresses many deficient lines.
The present histogram does not disprove such a geometric theorem: no
realizability in a projective plane, no ordering of the histogram into an actual
window profile, and no perfect-difference correlations at other lengths are
asserted.

## 5. Exact finite checks

`verify_one_sided_moment_model.py` implements the displayed integer construction
for h=1,2,4,8,16. It verifies the exact first two moments, exact variance,
support and multiplicities, the moment bounds (2), and the one-sided lower bound
(3), using rational arithmetic. The output reports exact floor/ceiling brackets
for the normalized moments, avoiding rounded floating-point values.
