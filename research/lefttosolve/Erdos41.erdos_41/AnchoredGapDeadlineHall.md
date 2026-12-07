# Occupied-site Hall bounds for marked gap deadlines

Written partial theorem, not kernel-verified. Extends MarkedTemplateShadowCriterion.md by using all pair cuts, exact old-anchor signed occupation and unequal-deadline matching, instead of only distinct adjacent gaps.

Let P be a nonempty finite subset of an integer B3 set A. Take distinct positive-gap endpoint pairs in A\P, with sorted gaps d_1<...<d_l (B2 follows by padding). Put

    O(P) = P union {x+y-z : x,y,z in P, z not in {x,y}}.

All labels p±d_j, p in P, are distinct and outside O(P). Indeed equality p+b-a=p'+b'-a' gives equal multisets {p,b,a'}={p',b',a} by B3. The unique old anchor agrees and B2 identifies the tail endpoints since a!=b. Equality to an old primitive signed label would give an equal triple with exactly one tail site on each side, forcing a=b; equality to an old anchor similarly contradicts B2. Two primitive old labels can agree only when their negative sites agree, by the same multiset argument, then their unordered positive pairs agree. No primitive old label belongs to P. Thus |O(P)|=|P|(1+binom(|P|,2)).

## Interval Hall certificate

For sorted positive integer deadlines h_j>=d_j put F=Z\O(P). The 2|P|l requests (p,j,sign) admit an injection into the free-site intervals

    I_(p,j,+)=F intersect [p+1,p+h_j],
    I_(p,j,-)=F intersect [p-h_j,p-1].

The actual signed labels supply the injection. For a general system of such requests, the injection exists iff no interval is empty and every finite consecutive interval J of F contains at most |J| whole request intervals. Necessity is immediate. For sufficiency, any subset of requests has a union with disjoint consecutive components; each request lies inside one component, so the condition bounds the subset cardinality by the union size. Apply Hall's finite marriage theorem. It suffices to check intervals with endpoints among request endpoints, as any violating union component has such endpoints. Compress the free sites by r(x)=x-#{o in O(P):o<=x}; this maps F bijectively to Z and each request to an ordinary integer interval, without scanning the physical span.

For a common h write I_(p,sign)(h) for the windows and kappa_P(h)=0 if any window is empty. Otherwise

    kappa_P(h)=min_J floor(|J| / #{(p,sign): I_(p,sign)(h) subset J}),

over endpoint intervals containing at least one window. It is the largest number of copies of EACH window admitting an injection, equivalently the floor of the minimum union-size/number-of-windows ratio over nonempty subsets of windows. Hence it is nondecreasing in h. Define Q_P(j)=min{h>=1:kappa_P(h)>=j}, finite because the old ledger is finite. Actual d_j>=Q_P(j)>=j (a single window has at most h sites). For every nonempty subset S of P of t sites and span M,

    Q_P(j) >= ceil((t(2j+1)-M-1)/2),

since 2tj requests must use the hull [min S-h,max S+h] excluding the t old anchors. One can subtract all actual old occupied sites in the hull instead. The Hall test is still stronger, since it retains both one-sided windows and unequal deadlines. It is only a relaxation: it may assign different gap magnitudes to requests with the same j.

## Weighted pair-cut certificates

As in MarkedTemplateShadowCriterion.md let B act on consecutive gaps of m ordered vertices and let a dual certificate w=B^T lambda>=0 be nonzero. Consider K pairwise vertex-disjoint copies in A\P, with w dot g^(c)=lambda dot d^(c)<=C. Choose pair weights v_ab>=0 for 1<=a<b<=m subject to

    sum_(a<=i<b) v_ab <= w_i  (1<=i<m).

Telescoping gives sum_ab v_ab (x_b-x_a)<=w dot g^(c) in each copy. Sort the positive weights v_1>=...>=v_L>0. All KL recorded gaps are distinct, and their sorted values dominate Q_P(r). Rearrangement (exchange any inversion) minimizes weighted cost by pairing large weights with small gaps. Therefore

    K C >= sum_(j=1)^L v_j sum_(r=(j-1)K+1)^(jK) Q_P(r).       (1)

Every feasible v yields a certificate. The best bound is a concave piecewise-linear maximization, expressible by an LP with one inequality per assignment of quantiles to the repeated pair weights (include zero weights if optimizing over their support). Adjacent pairs alone give the old distinct-gap bound when Q_P(r) is replaced by r. Different weights on different copies also work, by sorting the full combined weight list and summing the individual budgets. Only disjoint endpoint PAIRS are required for this counting argument, with all endpoints outside P.

## Critical prefix and growing-template exponent

Suppose P contains t anchors of span <=D t^3 for every 1<=t<=p=|P|, D>=1. The hull bound implies Q_P(r)>=tr-Dt^3. For 12D<=r<=3Dp^2 take t=floor(sqrt(r/(3D))). Then t>=sqrt(r/(3D))/2 and Dt^3<=tr/3, giving Q_P(r)>=r^(3/2)/(3sqrt(3D)). For smaller r this follows from Q_P(r)>=r. For r>3Dp^2 take t=p to get Q_P(r)>=2pr/3. Thus if KL<=3Dp^2, integration of u^(3/2) in (1) gives

    C >= [2/(15 sqrt(3D))] K^(3/2) Phi(v),
    Phi(v)=sum_(j=1)^L v_j (j^(5/2)-(j-1)^(5/2)).            (2)

For larger KL use Q_P(r)>=min(r^(3/2)/sqrt(3D),pr)/3 termwise. Copy count at fixed dual weight profile is O(C^(2/3)) instead of O(C), provided enough disjoint cubic-budget anchors are available.

If w_i>=w0>0 on m0-1 contiguous cuts, put v=w0/floor(m0^2/4) on all L=binom(m0,2) pairs inside the run. The maximum number of pairs crossing a cut is floor(m0^2/4), so feasible; Phi=v L^(5/2). Thus C>=c D^(-1/2) w0 K^(3/2)m0^3 for an absolute c>0 under KL<=3Dp^2. Adjacent-only charges give at best m0^(5/2). In particular K disjoint m0-point rows of span<=H satisfy K<=O(D^(1/3)H^(2/3)/m0^2) with enough anchors. The elementary unweighted corollary follows from existing signed capacity; the new feature is the weighted cut and occupied-site unequal-deadline Hall certificate.

## Strict separation examples

For P={0,4}, O(P)={-4,0,4,8}. At h=3 the positive window at 0 and negative at 4 are both {1,2,3}; kappa_P(3)=1, although every occupied-site hull inequality for nonempty anchor subsets permits two gaps. Also deadlines (1,5,6) pass each common-radius prefix test (kappa_P(h_j)>=j) but fail joint Hall: compressed free interval [-2,2] contains six request intervals but has only five sites. Thus the scalar quantile table loses information, not only the hull bound. Neither example claims an actual B3 realization.

## Limits and regression

Fixed marked recurrence supplies feasible templates and does not force a dual vector on a growing system at the strength needed in (2). No unrestricted root implication or critical-density counterexample. Matching relaxation ignores shared magnitudes. This is distinct from MarkedTemplateShadowCriterion.md, DiagonalFreeGapSpectrum.md, TwoSidedPositiveSignedCriterion.md (exact collision criterion), and recent suffix-Pareto search work. Novelty limited to inspected notes.

Exact local regression: 50 B3 rows, 400 actual deadline vectors, 1600 arbitrary deadline vectors, 1500 generic interval systems, 936420 Hall cells, 603558 uniform capacity cells, 14136 compressed interval checks, 12714 new signed labels, 7666 old labels, 2151 quantiles, 23583 hull inequalities, 6400 uniform matching checks, 400 weighted cut checks, 1728 critical quantile inequalities. Both strict examples checked. No duplicate depth search or root filing.
