# What continuum signed-triple packing remembers

Worker w34. Erdős 241, 2026-12-04. Written analysis; not a Lean theorem or an arithmetic construction.

The finite energy argument bounds the number of proper blocks at one nonzero integer shift. This note identifies a structural limit on replacing that argument by a stronger *fractional* packing program after passage to macroscopic spatial profiles. It concerns the full continuous measures on the signed triples, not just their total mass. It does not relax or replace the discrete problem in the proof packet.

## The proposed continuum packing

Let f be a bounded continuous compactly supported nonnegative probability density on the real line, and μ=f dx. The calculations also hold for bounded measurable compactly supported densities for almost every shift, by Fubini. Put

    k = f*f*f,            g = f*f*f̃,             f̃(x)=f(−x),
    C(t) = (k*k̃)(t).

A block has three positive labels p₁,p₂,p₃ and three negative labels n₁,n₂,n₃, with sum(p)−sum(n)=t. Its two triples are separately unordered. Treating them as ordered but dividing by 3!²=36 is convenient and gives the same incidence measures for symmetric tests.

For λ>0 put a finite measure B_t on ordered blocks by giving (p₁,p₂,p₃,n₁,n₂) density

    (λ/36) f(p₁)f(p₂)f(p₃)f(n₁)f(n₂)f(n₃),
    n₃=p₁+p₂+p₃−n₁−n₂−t.

This is the five-dimensional slice with the indicated parametrization, not a six-dimensional density on a positive-volume fiber. Solving for a different coordinate gives the same measure by a linear change of variables of determinant of absolute value one. Thus it is symmetric within each sign. Equalities of any two distinct labels impose another independent affine equation and have zero B_t mass. Its total mass is λ C(t)/36. Integrating the measures in t recovers λ μ^⊗6/36. In particular the measures at different shifts are not chosen independently.

## Every signed triple incidence marginal

A positive mixed atom consists of an unordered positive pair u,v and a negative singleton w. There are nine such atoms in a block, since one chooses two of three positive labels and one of three negative labels. Its continuum universe is represented by the reference measure (1/2) μ³ tested against functions symmetric in u,v. The factor one half removes the pair ordering. Write s=u+v−w. For any nonnegative such test Φ, the total positive mixed incidence of B_t is

    (λ/4) ∫ Φ(u,v,w) g(s−t) dμ(u)dμ(v)dμ(w).

Indeed fixing two positive and one negative labels leaves the signed value of the two remaining negatives minus the remaining positive equal to s−t. Integrating the complement gives g(s−t); all nine choices have the same marginal and 9/36=1/4. A negative mixed atom is parameterized instead by its two negative labels u,v and positive singleton w, and has density factor (λ/4)g(s+t) against μ³. Hence λ||g||∞≤2 is sufficient for both entire mixed-incidence measures to be dominated by their universe measures, simultaneously for every shift.

There is also one pure positive atom and one pure negative atom per block, consisting of the whole triple of its sign. Each universe measure is μ³/6 on symmetric tests, accounting for all six orderings. With v=u₁+u₂+u₃, the pure positive and negative incidence measures have densities (λ/36)k(v−t) and (λ/36)k(v+t) against μ³, respectively. Thus λ||k||∞≤6 supplies the two remaining domination constraints. For a symmetric spatial density, k and g are translates and the mixed cap already implies the pure cap. The same conclusions hold for a measure with a density symmetric about any center.

It follows that the continuum packing program imposing the common shift and capacity one for *all four types of signed triple*, on every measurable atom set, admits the block measures B_t at mass λ C(t)/36 whenever the two stated triple convolution caps hold. The result is not limited to checking finitely many moments, or only to coordinate-wise marginal bounds. Any consequence of these specific fractional domination constraints alone must hold for this family.

## Consequence and precise limits

After scaling ordered distinct six-tuples by m³, the independent-profile macroscopic density prediction at shift t is λ C(t). The constructed block measure has exactly that ordered mass (36 times its mass). Therefore an upper bound derived solely from that *continuum fractional program* cannot exclude this prediction for a profile that already satisfies both triple convolution caps. This does not prove that the microscopic six-tuple count of any actual sequence equals that prediction at any individual shift.

For uniform density on [0,1], ||g||∞=||k||∞=3/4 and λ=8/3 is feasible. As nonzero macroscopic shifts tend to zero, λ C(t) tends to (8/3)(11/20)=22/15. At a literal zero **integer** shift the B3 property excludes every proper block, despite the positive continuum slice mass: the discrete diagonal and the scaling limit are different. The earlier integer-label arithmetic-progression matching witness in RESEARCH_SIGNED_PACKING_BARRIER.md gives a separate integral obstruction near this constant; its ambient labels are not B3.

Crucially, the construction here gives no discrete family of blocks, no B3 ambient label set, and no pairwise intersection statement for the support of a measure with nonatomic marginals. Domination is the fractional relaxation of capacity, not a realization of a disjoint matching. It also need not meet simultaneous finite arithmetic conditions, such as incompatibility between equal integer sums at distinct scales. The earlier covariance/pruning calculation is an actual finite bound; this note limits only what one can deduce by forgetting the integer data and retaining the specified continuum packing constraints.
