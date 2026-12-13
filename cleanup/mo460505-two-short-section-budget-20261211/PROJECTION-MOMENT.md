# Quotient plane incidence and second moment at weight 21

Conditional continuation of SPECIAL-HOSTS.md (cf0ab94064851a9a4343b70a58992971c2740942), in W102's regular ternary translation model only. Original model, construction reservations and mathematical attribution remain W102's and the prior contributors'. No unrestricted existence conclusion.

## Label-specific chart bounds

Assume the no-common-host weight-21 case. The previous argument forces internal weights (10,11), q=87 mixed charts of weight one and exactly two unlabelled shorts, both in mixed charts. There are 31 and 34 exclusive hosts for labels s,t respectively. Each projects to four charts, so the pure line incidence totals are 4*31-87=37 and 4*34-87=49. Write s_i,t_i for the numbers of pure charts containing exactly i parallel lines of the corresponding label, i=1,2,3. Put n_i=s_i+t_i and n=n_1+n_2+n_3. Then

    s_1+2s_2+3s_3=37,   t_1+2t_2+3t_3=49,
    n=34-U,   2 n_1+n_2=16-3U.

Each label needs at least ceil(37/3)=13 and ceil(49/3)=17 pure charts, so n>=30 and U<=4, improving the former U<=5. The lower bound U>=2 persists.

All 21 exterior shorts outside mixed charts are pure labelled shorts: all have weight zero and exactly one host. Specifically 3*31-87=6 belong to s and 3*34-87=15 belong to t. No neither-labelled chart contains a short. Thus at least n-21>=9 pure charts contain no exterior short (at least 11 if U=2), and at least seven s-pure charts contain none. Moreover n_3>=18+2U>=22, so at least n_3-21>=1 full pure chart has no short at all. A full pure chart here means three parallel labelled lines, not three shorts.

## Ordinary projected planes

Of the 44 exceptional hosts, two are special and meet R in one vector dimension. Each of the remaining 42 is disjoint from R as a vector subspace, so its quotient image is a projective plane in PG(4,3). Keep this as a multiset of planes, indexed by hosts: distinct hosts can have equal images. Each such host contributes exactly one exterior projective point per chart of its image.

Let r(C) be the number of these 42 projected planes through chart C, counted with multiplicity. The chart is an affine plane with nine exterior points. The total number of host incidences at these points is 9+3 times the sum of their weights, since every nonshort has host degree one and every short has degree 1+3w. Every labelled line and every special line contributes exactly three incidences. Thus r(C) is divisible by three. More precisely:

* In a mixed chart the weight sum is one, there are two labelled lines, and j special lines, so r(C)=6-3j.
* In a pure chart with i labelled lines the weight sum is zero and no special host meets it, so r(C)=9-3i.
* Neither-labelled charts have weight zero; two distinct such charts contain one special line each, giving r=6, and the other U-2 give r=9.

Each special host meets exactly three mixed charts and one neither-labelled chart. Their quotient lines are distinct because their zero-short charts are distinct and a zero-short chart of one cannot meet the other. Hence they have at most one common chart, which must be mixed. Let epsilon in {0,1} denote their common chart count. There are 81+epsilon mixed charts with j=0, 6-2epsilon with j=1, and epsilon with j=2. This yields the complete multiplicity histogram (row entries are chart counts):

    r=0: n_3+epsilon
    r=3: n_2+6-2epsilon
    r=6: n_1+83+epsilon
    r=9: U-2.

The chart counts sum to 121 and sum r(C)=546=42*13.

## Exact intersection second moment

For the 861 unordered pairs of indexed ordinary projected planes, let L count pairs whose projective intersection is a line, and D pairs with equal projected planes. The other pairs intersect in a point: two vector three-spaces in a five-space have intersection dimension at least one. The pair-incidence second moment is

    sum_C binom(r(C),2) = 861+3L+12D.

From the preceding histogram it is also

    3(n_2+6-2epsilon)+15(n_1+83+epsilon)+36(U-2)
      =1239+9epsilon+27U+9n_1,

using 2n_1+n_2=16-3U. Therefore

    L+4D=126+3epsilon+9U+3n_1,
    144 <= L+4D <= 171,
    L+D <= 861.

The upper bound uses U<=4 and 2n_1<=16-3U, hence 9U+3n_1<=42 and 126+3+42=171. This is an exact restriction on the quotient projection multiset, not a count of actual host intersections. Equal projections must not be collapsed when computing it.

## Additional modular pruning

For any projective line ell in PG(4,3), sum_{C in ell} r(C) is divisible by three. Each ordinary projected plane meets ell in zero, one, or four points; the nonempty intersections contribute one modulo three. Thus the number of ordinary planes meeting ell, and also the number disjoint from ell, is divisible by three. Full pure charts are avoided by every ordinary plane. This gives a direct necessary modular constraint for a future quotient-plane search.

For any quotient hyperplane J (40 charts), let h be the number of all original hosts contained in its inverse image in V. Its inverse image is a vector six-space containing R, with 364 projective points. Counting host incidences in this six-space gives 364+3(21+q_J)=4*109+9h, where q_J counts its mixed charts. Consequently q_J=3+3h. In particular the 87 mixed charts form a 3-divisible point set, and the 34 remaining charts meet every quotient hyperplane in 1 modulo 3 points. These are necessary conditions, not a construction.

## Verification scope

The accompanying exact integer regression enumerates all pure-chart multiplicity profiles and both choices of epsilon; it checks the histogram, second moment and extrema. The 90 rows are arithmetic possibilities only, not realizable geometries. ProjectionMoment.lean proves arithmetic consequences of these counts, not the geometric derivation. Independent owner review is required; no root filing or constructive scope change.
