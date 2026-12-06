# Equality classification for the sharp image-degree bound

Use the notation of EXACT_COLLISION_LAW.md. Let A,B be finite nonempty subsets of a binary vector space, S=A+B, n=|S|, a=|A|, b=|B|, and E the number of distinct image edges of the grid. Write Stab(X) for the translation stabilizer of a set.

## Theorem

The sharp bound 2E ≥ n(a+b−1)−ab is an equality if and only if at least one of the following holds:

1. (A+A)∩(B+B) = Stab(A)∩Stab(B). Equivalently, the quotient sum map modulo the common stabilizer is injective.
2. A+A ⊆ Stab(B).
3. B+B ⊆ Stab(A).

In particular, for a pair with trivial common stabilizer and a genuine sum collision, equality is possible only when one projection is contained in an affine coset of the other projection's stabilizer. If both individual stabilizers are trivial and there is a collision, the inequality is necessarily strict. No hypothesis on the old signs is needed.

## Proof

The degree bound proved in EXACT_COLLISION_LAW.md is an equality iff the represented neighborhood (A+b)∪(a+B) depends only on s=a+b. Translating by s, this is equivalent to

    (A+a)∪(B+b) = (A+c)∪(B+d)   whenever a+b=c+d.       (1)

Suppose equality holds and fix h≠0 in (A+A)∩(B+B). In W/<h> classify the cosets of the order-two subgroup <h> according to their intersections with A and B. Let C be the set of full A-cosets, P the set of singleton A-cosets; let D be the set of full B-cosets, Q the set of singleton B-cosets. C,D are nonempty because h is a common difference.

For any c∈C,d∈D choose lifts a∈A and b∈B. Since a+h and b+h are also in the projections, (1) implies the union (A+a)∪(B+b) is invariant under h. The same is true for the choices a+h,b, whose sum is different but which still satisfy (1) with a,b+h.

If p∈P, then the coset p+c contains a single point of A+a. Switching a to a+h exchanges that point with the other point of the same coset, leaving B+b unchanged. In order for both unions to be h-invariant, B+b must contain both points: if B+b contains none, both unions are singletons; if it contains one, one of the unions is a singleton. Thus p+c+d∈D. Consequently

    P+C ⊆ Stab(D),   Q+D ⊆ Stab(C).                    (2)

The second inclusion follows by interchanging A and B. Finiteness is used here: translating D into itself is equivalent to preserving D.

We claim P and Q cannot both be nonempty. If P is nonempty, fix p∈P. For any c,c'∈C, (2) gives c+c'=(p+c)+(p+c')∈Stab(D), so C+C⊆Stab(D). Since C is nonempty, Stab(C)⊆C+C and hence Stab(C)⊆Stab(D). Symmetrically if Q is nonempty, Stab(D)⊆Stab(C). If both are nonempty these stabilizers coincide, say with H. Then C+C⊆H puts C inside one H-coset, while Stab(C)=H makes C a full H-coset. But for any p∈P, (2) gives p+c∈H and therefore p∈C, contradicting disjointness of the full and singleton coset sets.

If P is nonempty, we have just shown Q is empty. Thus B is invariant under h and is the full preimage of D in the quotient. Again (2) implies C+C⊆Stab(D) and P+C⊆Stab(D); taking any c₀∈C shows C∪P lies inside one coset of Stab(D). Hence (C∪P)+(C∪P)⊆Stab(D). Every difference of A lifts such a quotient difference; because B is the full preimage of D, this gives A+A⊆Stab(B), condition 2. The case Q nonempty yields condition 3.

The only remaining possibility is that every nonzero common difference h has P=Q=∅. Then each such h preserves both A and B. Every common stabilizer element is a common difference because the sets are nonempty. This establishes condition 1.

Conversely, under condition 1 any two representations of s differ by a common period, so (1) holds. Under condition 2 every A+a lies inside Stab(B). More directly, for any a'∈A the difference a+a' stabilizes B, hence a'+b∈a+B whenever b∈B. Therefore A+b⊆a+B and the represented union is simply a+B, independent of a∈A. This gives (1) in its translated form too: B+b=B+d whenever b+d=a+c∈A+A⊆Stab(B); A+a⊆B+b since b∈B and A+a⊆Stab(B). Condition 3 is symmetric. QED.

## Next mathematical consequence

The previous periodic reduction plus this equality classification identifies exactly all extremizers of the uniform lower bound on E. Any genuinely aperiodic pair with neither projection lying in a coset of the other's stabilizer has extra image edges beyond the base bound. Quantifying that extra term in terms of partial h-orbit densities or additive energy is the next task. This still does not settle the asymptotic Erdős 161(i) comparison.

Independent exact graph audit: {"exhaustive":65025,"random":6000,"equality":10196,"quotientInjective":9018,"spanAStabilizesB":3392,"spanBStabilizesA":3384,"equalityAperiodicCollision":1110,"strict":60829}. The three classifications overlap, so their counts need not sum to the number of equality cases. This is an analytic proof, not a kernel-verified root or claim of external novelty.
