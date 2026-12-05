# Sharp mixed left/right predecessor transport past the parabolic cutoff

Write N(X) for all true sphere-(d−1) neighbors of X⊂S_d along **either a left or a right** original marked letter. For every projective principal quotient, every d≥3 and every X in its projective sphere,

    |X| ≤ [F_(d+2)/F_(d+1)] |N(X)|.

In the actual signed group the same sharp inequality holds for every subset at **every** d≥4 with d≥B+2, where B is the last exponent with delayed central lift. At all signed radii d≥4 one has the unconditional substitute

    |X| ≤ r |N(X)| + 2r + 2·1_(A<B and d=A+2),      r=F_(d+2)/F_(d+1).

The additive term can be restricted to explicitly identified vertices below. This is a statement about arbitrary subsets of the physical spheres, stronger than a total-cardinality comparison. In particular beyond the cutoff, for any d≥e≥max(3,B+1), any signed subset at d has at least [F_(e+2)/F_(d+2)]|X| distinct ancestors at e by descending paths of mixed left/right edges. It does not presume a unit-capacity matching.

## Projective allocation and ordinary signed lifts

Use the balanced allocation of e2fd9c27c0116ddcdb376c1cb6a9da0801033fc2 at length d. Assign each finite projective canonical word its two endpoint shares. The prefix is an actual predecessor by right multiplication and the suffix is one by left multiplication. Both are canonical projective words in the finite quotient. Restrict to any given family X: all its unit mass reaches N(X), with at most r at a parent. This proves the projective assertion and gives one simultaneous fractional transport for the entire projective sphere.

In the signed group call a child ordinary if its projective height is d. At a projective parent p of height d−1 with both signed lifts at height d−1, lift the incoming projective edge using a fixed choice of the signed generator for that marked direction. The map on the two signs is a bijection, on either side of multiplication. Thus no individual signed parent receives more than the sum r of its projective allocations. The signed word need not be given two simultaneous compatible deletions in a single spelling; each recipient is an actual marked neighbor of the given signed vertex, of the correct height.

A bad projective parent has only one lift at height d−1. Such a parent must be t^(±(d−1)) with positive delay. There are at most two. If a projective prefix/suffix edge uses s, select the rotation sign leading to the genuine low lift. If it uses a translation, the canonical parent is a pure word, so the whole canonical edge word is also pure (inverse translations cannot be adjacent). A zero-delay exponent with a pure spelling is either shorter or has an equally short s-initial competitor, as proved in the signed-ratio note. Hence an ordinary signed child on this pure canonical edge has the genuine pure signed lift, and its translating predecessor is the genuine low parent. The two possible signs of an ordinary child can at worst double the projective influx to a bad parent; each of these at most two actual parents has load ≤2r. Omitting from X all children charging a particular bad parent omits its possible excess entirely.

## Delayed children occupy separate predecessor vertices

A remaining child has the form −T^(±k) with k+δ_k=d and δ_k=1 or 2. If δ_(k−1)=δ_k, assign it by translation to −T^(±(k−1)). This is an actual signed parent at d−1 with projective height k−1<d−1. No ordinary allocation could have used it. These assignments are injective: at d≥4 one has k≥2, the two parent exponents of opposite signs are distinct when the children are distinct, and the parent exponent magnitudes for different k are different. At an even antipode there is just one child to assign. Each fresh parent receives one unit, within capacity r.

Only the transition k=A+1 when A<B can have δ_(k−1)>δ_k>0. At most two signed children then occur, at d=A+2. Each has a marked predecessor by deleting the last edge of a shortest spelling. Including their masses gives the asserted additive bound. If d≥B+2, both bad ordinary parents and exceptional delayed children are absent; regular delayed children can still be transported exactly by the preceding argument. When n=2 there is no nonempty input at d≥4. Iterating the capacity bounds in the exact range proves the multi-step neighborhood estimate.

## Why the unrestricted zero-error subset assertion is false even in integral balls

For each fixed d≥4 choose a modulus whose signed ball through radius d+1 is integrally injective. At radius d−1 the two vertices −T^(±(d−3)) have just one outward neighbor each under the union of left and right marked moves, namely −T^(±(d−2)). Indeed any rotation neighbor projects to a nonparabolic point of length d−2, with equally distant signed lifts. The other translation direction goes inward. Take X to be the sphere at d with just the two outward endpoints removed. Then |X|=4F_(d+2)−2 and |N(X)|≤4F_(d+1)−2. Hence |X|−r|N(X)|≥2(r−1)>0. The total-sphere sharp ratio does hold there; allowing both ends of geodesics does not remove the signed subset obstruction. The arbitrarily large integral-ball examples contrast with the exact signed full-subset transport at late radii past B+1.

The independent four-entry matrix replay constructs every original group vertex for levels 3 through 32 and all the tested integral words. An integer maximum flow places F_(d+1) units on each child and capacity F_(d+2) at every physical parent; its incidence set contains *all* marked left and right predecessors. In the integral spheres at each d=4,…,16 it finds a minimum cut with (4F_(d+2)−2,4F_(d+1)−2) vertices on the two sides, attaining the obstruction size above. At n=8 the genuine finite d=4 witness has 29 children and 18 parents (29·5>18·8). The integral leading sizes at that radius are 30 and 18. At n=32 the unrestricted sharp subset test fails through d=12 inclusive and passes thereafter in this physical enumeration.
