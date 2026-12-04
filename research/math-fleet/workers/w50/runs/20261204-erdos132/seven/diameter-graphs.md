# Seven points by deletion and the diameter graph

**Ordinary theorem.** Every seven-point planar set has at least two positive distances realized by at most seven unordered pairs. This is a proof of a known finite case. The argument below uses the five-site two-color cycle lemma and the six-site two-completions obstruction from this work, together with the classical planar diameter bound. The deductions in this note have not been formalized in Lean.

## Inputs and basic reductions

We use three facts.

1. The diameter of a finite planar set occurs on at most as many unordered pairs as there are sites (Hopf–Pannwitz).
2. In any five-site configuration all of whose distances belong to two distinct positive length classes, each site's degree in each length graph is two. This is the five-site two-color cycle lemma proved for this project. With five vertices, each color graph is a five-cycle.
3. No six-site configuration has all but at most one unordered pair in two prescribed distinct positive length classes. This is the six-site two-completions obstruction: remove the possible exceptional pair's endpoints in turn. In each of the two resulting five-site sets each vertex has degree two in the first length graph. At each common site the two missing neighbors must therefore contribute the same color. The four common sites are all equidistant from the two removed sites and hence collinear, whereas four collinear sites determine at least three distances.

Suppose the theorem fails. Each frequent distance occurs on at least eight pairs. The 21 pairs allow at most two frequent lengths. The six-site obstruction rules out at most two realized lengths, since a six-site subset would then already violate it. There are consequently exactly two frequent lengths, say a<b, and one rare length c. The diameter bound shows that c is the largest of these. Write C for the graph of the c-edges and k for its edge count, so k≤5. After deleting any site at least two C-edges must remain by the six-site obstruction. Thus deg_C(v)≤k−2 at every site, and k≥3.

Every endpoint of a diameter is a strict hull vertex. The diameter disk about its partner has a supporting tangent which meets that disk only at this endpoint. Two disjoint diameters cross in their interiors. Indeed, their four endpoints are in strictly convex position, and in every strictly convex quadrilateral the sum of its crossing diagonal lengths is strictly greater than the sum of either opposite pair of sides, by triangle inequalities at their intersection. Two disjoint noncrossing diameters would therefore give a pair of diagonals with sum greater than 2c. We will use the same strict sum inequality repeatedly.

Any permutation of a noncollinear finite planar set preserving all pairwise distances extends to a Euclidean isometry: map three noncollinear sites to their images by the unique matching triangle isometry, then determine each other site by its distances to those three anchors.

## No five independent vertices

A C-independent five-set would realize only a,b. Its first color graph is a five-cycle, and its cyclic shift preserves both color graphs. The induced isometry has order five, since its fifth power fixes three noncollinear sites and its action on the five-set is nontrivial. It is a rotation of order five, and the five points form a regular pentagon.

An outside sixth point x must have at least two c-edges to the pentagon by the six-site obstruction. Normalize its circumradius to 1, and write s=2sin(π/5) and L=2sin(2π/5) for its side and diagonal, the two lengths a,b in these units. The center cannot have a c-edge since 1<L<c. For a noncentral x, having two farthest pentagon vertices means that the direction opposite x bisects the gap between adjacent vertices: squared distance is strictly ordered by the opposite ordering of the projections onto x. In an odd regular pentagon the ray through x therefore passes through a single vertex z. Write x=t z with t>0. Exactly two vertices are farthest. The other three have the two strictly ordered distances |t−1| and m, the latter attained at the neighbors of z. They must therefore be s and L in that order. Since s>1, |t−1|=s gives t=1+s. The cosine formula gives

    m²=(t−1)²+2t(1−cos(2π/5))=(2+s)s²>3s².

But L/s=2cos(π/5)<√3, since π/5>π/6. This is impossible. Thus every vertex cover of C contains at least three sites.

## The possibilities for C

The graph C contains no triangle. Otherwise any diameter edge disjoint from the equilateral triangle would cross the relative interiors of all three sides, which a straight line cannot do. Each of the at most two remaining edges therefore has an endpoint among the triangle vertices. Choose such an endpoint for each and extend to two triangle vertices if needed. Those two vertices cover C, contradicting the preceding section.

The graph C contains no four-cycle: on any four strictly convex sites only one of the three pairings by disjoint segments crosses, whereas the two opposite-edge pairings of a four-cycle of diameters would both have to cross. With at most five edges, C is thus either a forest or a five-cycle with two isolated sites. A forest's minimum vertex cover size equals its maximum matching size. An elementary proof chooses a leaf and its neighbor: one can take their edge in a maximum matching and the neighbor in a minimum cover, then remove both vertices and induct. A forest C must therefore have three disjoint diameter edges.

## Six endpoints of a diameter matching

Label the six endpoints in strictly convex cyclic order v₀,…,v₅, taking indices modulo 6. Each of the three matched chords crosses both others, so its endpoints are opposite in this order: the other four sites lie two on each side. Put

    s_i=|v_i−v_(i+1)|,    t_i=|v_i−v_(i+2)|,    |v_i−v_(i+3)|=c.

No side s_i can be another diameter. Its endpoints lie on different matched chords, and it cannot cross the third disjoint matched chord. Thus each s_i belongs to {a,b}. By the strict diagonal-sum inequality for each consecutive quadruple,

    t_i+t_(i+1) > c+s_(i+1).                                      (1)

When both t_i,t_(i+1) are ordinary (different from c), (1) forces both to be b and forces s_(i+1)=a. If exactly one is c, its ordinary neighbor must be strictly larger than s_(i+1), so the neighbor is b and the side is a.

**No extra c-chord.** All t_i=b and all s_i=a. Cyclic shift extends to an order-six isometry which preserves convex cyclic order, hence is a rotation; the six sites are a regular hexagon. Normalize its side and circumradius to 1, so c=2. For a noncentral seventh site x of radius r, choose the nearest hexagon vertex by angle and let θ≤π/6 be its angular separation. The minimum allowed distance is 1, so 1≤r²+1−2r cos θ and r≥2cos θ≥√3. The squared distance to the opposite vertex is r²+1+2r cos θ≥7>4, impossible. The center is the sole possibility, and the full set then has distance multiplicities 12,6,3. Two of these are rare, contrary to the assumption. This excludes an induced three-edge matching irrespective of the total k.

**One extra c-chord.** Relabel so t₀=c. Formula (1) gives t₁,…,t₅=b and every s_i=a. Thus the six equal oriented side vectors have five identical consecutive turning angles θ: a two-step chord determines the intervening turn on a strictly convex equilateral polygon. In cyclic order these six side vectors form a geometric progression of ratio exp(iθ). Closure forces exp(6iθ)=1, and the remaining positive turn implies 0<5θ<2π. Hence θ=π/3. This is a regular hexagon again, contradicting t₀=c while the other two-step chords equal b.

**Two extra c-chords.** These exhaust all five diameter edges, so the seventh site has distances only a,b to the six. The two extra chords are among the t_i. Their indices cannot differ by three because those two disjoint chords would not cross; up to relabeling the possibilities are t₀=t₁=c and t₀=t₂=c.

- For t₀=t₁=c, (1) gives t₂=t₃=t₄=t₅=b and s₂=s₃=s₄=s₅=s₀=a. The chain v₂,v₃,v₄,v₅,v₀,v₁ has five equal side vectors with four equal successive positive turns θ. It consists of consecutive iterates of a rotation by θ on a circle: the complex side vectors are w,w exp(iθ),…,w exp(4iθ), and their partial sums are a translate and complex multiple of exp(ijθ), j=0,…,5. The distance |v₂−v₅|=c spans three steps, whereas |v₂−v₀|=c spans four. Thus cos(3θ)=cos(4θ). Four of the six positive exterior angles equal θ, so 0<θ<π/2. The only possibility is θ=2π/7. The six sites are a regular heptagon with one vertex omitted. Each of the three chord lengths occurs five times in this six-set, because each occurred seven times in the full heptagon and deleting a vertex removes two of each. Since k=5, the frequent lengths must each occur eight times in the seven-set; the new site must supply three of each. If the new site is the circle center its six distances agree. Otherwise its two circles of radii a,b meet the six-site circle in at most four sites in total. Both cases are impossible.
- For t₀=t₂=c, (1) gives t₃=t₄=t₅=b, and the inequality involving t₀,t₁ forces the ordinary t₁ to be b. All six sides are a by (1). The permutation v_i↦v_(4−i) preserves all pairwise distances, since it preserves sides, the exceptional two-step chords, and opposite pairs. Its extended isometry fixes v₂,v₅ and moves v₀, so is reflection about their line. Take v₂=(0,0), v₅=(c,0), v₀=(u,h) and v₁=(w,j) on the same side with h,j>0. Their respective images are v₄=(u,−h) and v₃=(w,−j). Since |v₀−v₄|=t₄=b and |v₁−v₃|=t₁=b, we have h=j. Both coordinates u,w belong to [0,c], since the sites belong to both closed disks of radius c centered at v₂,v₅. Now |v₂−v₁|=|v₅−v₀|=a gives w=c−u. Consequently |v₅−v₁|²=(c−w)²+h²=u²+h²=|v₂−v₀|²=c², contrary to |v₅−v₁|=t₅=b.

This excludes every possible six-endpoint matching and hence every forest C.

## Five-cycle with two isolated sites

Place the two isolated sites at (−h,0),(h,0), h>0. Their distances to each of the five cycle sites lie in {a,b}. The difference of the squared distances to the two isolated sites is 4hx for a site of first coordinate x (subtract the squared distance to (h,0) from the other). Thus the cycle sites belong to the vertical lines x=0 and x=±s, s=(b²−a²)/(4h)>0. On the two outer lines the possible sites are (±s,±t) for the same t≥0. Indeed their sum of squared distances is a²+b², so the common value of t² is (a²+b²)/2−h²−s² when either outer line is occupied.

The five cycle sites are all strict hull vertices; at most two lie on any line. Therefore at least three lie on the outer lines, forcing t>0. If all four lateral sites occur, those four form a rectangle. Any four vertices of the five-cycle induce three diameter edges, but a nondegenerate rectangle can have at most two pairs at the global diameter (its diagonals). So there are exactly three lateral sites and two central sites.

By reflecting either coordinate axis as needed write the lateral sites as U=(−s,t), V=(−s,−t), W=(s,t). Then both |U−V| and |U−W| are strictly smaller than |V−W|≤c. The degree of U in the diameter cycle is two, so U must be at distance c from both central sites. These two distinct sites have first coordinate zero and hence have the form P=(0,t+v), Q=(0,t−v) for some v>0. But

    |P−V|²=s²+(2t+v)²>s²+v²=|P−U|²=c².

This contradicts the global diameter. All rare-graph cases have now been eliminated. The unrestricted seven-site conclusion follows as ordinary mathematics. The current note contains no new checked Lean theorem. Neither general assertion of Erdős 132 follows from this finite argument.
