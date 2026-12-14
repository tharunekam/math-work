# Boundary-sensitive translation capacity and polynomial-fingerprint obstruction

Classification: RESEARCH_ONLY. New restricted arguments, not the exact root or a claim of historical novelty.

## Boundary-sensitive capacity (arbitrary finite planar sets)

Let A,B be finite nonempty planar sets with m,n points. Consider a positive actual distance label L and its set V of k distinct displacement vectors b-a. All vectors lie on one circle, so any three distinct vectors are noncollinear. Write E for the number of actual edges of label L, M=max(m,n). Then, if k>=3,

    2 E <= k(m+n) - ceil(k sqrt(M)).
    
Always also E <= k min(m,n). The statement applies to any subset of displacements on a common circle, if all edges for those displacements are counted; for arbitrary edge subsets it remains an upper bound.

Proof: for each v in V write D_v=|A symmetric_difference (B-v)|=m+n-2|A intersect (B-v)|. Then sum D_v=k(m+n)-2E. For any two distinct v,w the symmetric-difference triangle inequality gives |A symmetric_difference (A+v-w)| <= D_v+D_w. Each occupied line of A parallel to v-w contributes at least two points to this symmetric difference: translate a finite nonempty subset of a line by a nonzero vector, and the two extremal endpoints are different. Let r(v,w) count those lines. Hence D_v+D_w>=2r(v,w). For a triple of distinct vectors, their three difference directions are pairwise nonparallel. Each pair of line families distinguishes all points of A (two nonparallel lines intersect at most once). Their counts r1,r2,r3 have each pairwise product >=m. Thus r1+r2+r3>=3 sqrt(m) by AM-GM. Summing the three pair inequalities gives D_v+D_w+D_z>=3 sqrt(m). The same proof translating B gives >=3 sqrt(n). Sum over all triples: each D_v occurs binom(k-1,2) times, and 3 binom(k,3)=k binom(k-1,2). Therefore sum D_v>=k sqrt(M). Integrality gives the ceiling. No assumption about a lattice, congruence, connectedness, or independence of prime choices is needed.

For congruence-cell pairs in singleton strip masks, the nondividing product Q gives a common displacement residue, so the earlier angular cap may bound k without knowing actual labels. When a cap c>=3 is known for all possible scalar labels in a matched pair of cells of sizes m,n, the expression min(c min(m,n),floor((c(m+n)-ceil(c sqrt(M)))/2)) bounds every label with actual k>=3 by monotonicity. To include k<=2, take the maximum of that expression and min(2min(m,n),m+n-1): two distinct translation vectors give a union of paths, as in generation 182. Clip the resulting bound by mn. In particular the k>=3 formula need not dominate the crude degree cap for k<=2 at tiny cell sizes. This is a necessary edge capacity, not an existence claim. Actual-label census uses witnessed displacement count and incident vertices and is diagnostic, not a standalone unknown-palette lower bound.

## Actual translation patches with three equal displacements

Use Eisenstein norm N(x,y)=x^2-xy+y^2. For positive split-prime product q set
 v=(2-q^2,3q-q^2), u=(2q^2-q,q^2-2q), w=(2q^2-2q,q^2-4q).
These are from the previous four-fiber witness. The three distinct vectors v,v+u,v+w have the same positive squared norm L=(q^2-q+1)(q^2-2q+4); det(u,w)=-3q^3 !=0. Given finite masks I,J in Z^2, take A=a+u I_x+w I_y and B=a+v+u J_x+w J_y. CRT choose a with local split projections (0,-2); since v=(2,0) mod q and u,w=0 mod q, the two colors are disjoint strict opposite arms at every selected p. The construction is not an independent sign cube. Append distinct core points if actual active primes are needed. For square I=J={0,...,t-1}^2, all three equal displacement types occur, furnishing at least 3t^2-2t edges at L. This is the correct complete mixed-distance setting, not just a chosen graph.

For difference word (i,j) in J-I put s=i+j, h=i+2j. Expansion gives
 N(v+i u+j w) = L+3q^2 [q^2 s(s-1)-q h(s-1)+h^2-3h+2s].
If |i|,|j|<=D with D>=1 and q>50D^2, the three coefficient differences have absolute value less than q (constant difference <=18D^2+26D<=44D^2; middle difference <=18D^2). Equality of integer labels forces equal constants by reducing modulo q, then equal middle coefficients, then equal leading coefficients. Thus actual labels equal iff the three fingerprints agree.

A fingerprint has at most three words in the whole integer plane. The leading coefficient forces s'=s or 1-s. For equal s!=1, the middle coefficient forces h'=h. For s=s'=1, the constant forces h'=h or 3-h. For different s,s' with s'=1-s and s not in {0,1}, the middle coefficient gives s h'=(1-s)h. Equal constants give
 0=(s-h)(2s-1)(2s-h)
by multiplying the constant difference by s^2 and using the middle relation. Since s is integral, h=s or 2s, corresponding to j=0 or i=0. There is at most one matching word on the other s-level. For s=0,s'=1, the middle forces h=0 and the constant then forces h'=1 or 2. The sole triple is (i,j)=(0,0),(1,0),(0,1). These cases exhaust all words since (s,h) is an invertible integral change of coordinates.

Consequently K>=|J-I|/3>=(|I|+|J|-1)/3 for nonempty arbitrary masks in this large-q regime. For the last inequality lexicographically order I and J and form a strictly ordered chain of sums using -I and J. The bound is linear uniformly in the color ratio. Appending a bounded number of cores does not change the obstruction's asymptotic force. In particular no epsilon/H certificate can result from these patches with q>50D^2 and both growing sizes.

For a square patch, D=t-1>=1. There are (2D+1)^2 words. At s=1 the involution (i,j)->(j,i) merges D pairs. The triple adds one more loss. On each coordinate axis the mirrored values s->1-s outside {0,1} yield D-1 pairs. These are all collisions and are disjoint except for the explicitly accounted triple. Therefore the exact pure palette is 4D^2+D+2 in the large-q regime. Smaller q allows arithmetic carry collisions and this formula need not hold. The complete mixed experiments test those as well.

## Evidence and limitations

translation-patches.js enumerates 100 actual configurations at five products, five sizes, two shapes and with/without three fixed core points per color. All distances and boundary comparisons are exact integers. The separate Python replay reconstructs anchors by CRT inverses rather than incremental search, uses the alternate positive norm, groups edges afresh and checks every boundary cap and all square fingerprints. Both give 526290 complete edges, 30514 label graphs, 232 strict improvements over the degree-only cap, and 50 primitive configurations with every selected prime active. Pure patches are nonprimitive; augmented configurations are primitive and have active and nonuniversal selected primes, but adding cores substantially increases the palette. These are not radius-matched comparisons, do not have subperiod radius, and do not provide growing weighted prime mass with a compressed palette. The proof of the capacity and fingerprint classification is ordinary mathematics; the companion Lean file only stages elementary algebra and a finite exact witness. Independent arithmetic replay and proof review are by the same worker, not an external reviewer.

A reporting field in the initial census marked largeQ true on augmented cases because the pure difference-word calculation was skipped (D=0). That flag is inapplicable there, and the corrected census sets it to null. No palette or boundary statistic changes. Root remains open; no upstream filing.
