# Residue-matched nondividing distance graphs are C4-free

Classification: RESEARCH_ONLY. Exact attained scalar distance labels, not a congruence envelope. No historical novelty or root claim.

Let N(x,y)=x²−xy+y². Fix distinct split primes p≡1 mod 3 and two affine singleton arms x+r_p y=u_p or x+s_p y=v_p at each p, with cores allowed. All points of disjoint colors A,B satisfy the masks; no independence assumption. For L>0 let G_L be the bipartite graph of actual edges with N(a−b)=L and Q=product of selected p not dividing L.

## Local matching

At p∤L, after subtracting the affine offsets, the pin and target are strict opposite axes: (0,u),(v,0) with uv≠0, and L=−uv mod p. Given either endpoint's residue pair, the other is uniquely determined by L mod p. Thus G_L decomposes into a partial matching of residue cells modulo Q in original coordinates, by CRT and invertibility of the split linear coordinate map. This also holds for the full congruence graph of any fixed vector of label residues, not only actual equal scalar labels.

## No four-cycle

If distinct a,a' and distinct b,b' form a four-cycle of actual equal distances, the two circles about a and a' of common radius sqrt(L) intersect at b,b'. Their radical axis is the perpendicular bisector of a,a'; reflection across the line a a' interchanges b and b'. Thus b+b'=a+a'. Alternatively put u=a'−a, v=b'−b, w=a+a'−b−b'. The four norm equalities imply B(u,v)=B(u,w)=B(v,w)=0 for B(x,y)=N(x+y)−N(x)−N(y). Positivity and the two-dimensional Gram identity force u,v linearly independent, so w=0.

At any selected p∤L local uniqueness gives a≡a' and b≡b' mod p (both coordinates). The midpoint identity gives 2a≡2b; p is odd, so a≡b, contradicting p∤L. Therefore G_L is C4-free whenever Q>1, including affine cores and arbitrary correlated masks. This improves the ordinary Euclidean at-most-two-common-neighbors bound to at most one.

More generally, for ANY integer planar point sets, the subgraph of a single equal-distance graph between two fixed distinct residue cells modulo an odd integer q is C4-free: the midpoint gives equality of the cells if a four-cycle exists. This does not require strip masks or split primes. The singleton hypothesis is only needed for the partial matching of cells.

## Exact integer group certificate

For positive cell sizes m,n and t=1 or 2, define
  f(E,k)= k binom(floor(E/k),2)+(E mod k) floor(E/k).
If a bipartite graph with E edges has at most t common neighbors per pair on either side, convexity of binomial(d,2) and double counting wedges give
  f(E,m)≤t binom(n,2), f(E,n)≤t binom(m,2).
Let Z_t(m,n,e) be the largest nonnegative E≤e satisfying both inequalities. This is a necessary upper bound, not an existence assertion for such a graph. In particular Z_1(2,2,4)=3, Z_2(2,2,4)=4.

To obtain a genuine palette lower bound without using actual scalar labels, partition all mixed edges by their vector sigma of norm residues modulo the selected primes. Let e_sigma be the exact congruence-group edge count. Write Q_sigma for the product at nonzero residues. Partition the congruence group into matched cell pairs modulo Q_sigma, with full color cell sizes m_u,n_v and congruence edge count e_uv. For Q_sigma=1 there is one cell pair. For Q_sigma>1 each actual scalar label in the group is C4-free, so its edge count is at most
  C_sigma = sum_{(u,v)} Z_1(m_u,n_v,e_uv).
For Q_sigma=1 use Z_2. The groups of actual scalar labels are disjoint and every mixed edge belongs to one group. Therefore
  K >= sum_{sigma:e_sigma>0} ceil(e_sigma/C_sigma).
All inputs to this lower bound can be computed by the split residue products alone; actual label counts are used only to replay and compare. Replacing Z_1 by Z_2 gives a weaker rigorous baseline. In contrast the separate actual-label audit conditions on already attained labels and their witnessed matching pairs; it is useful for auditing capacities but does not independently certify an unknown palette.

## Sharp primitive balanced witnesses

For any nonempty finite product Q of distinct split primes, solve a=(x,y) by CRT with projections (0,-1) at every selected p (centered arms). Choose v=(1,Q), w=(1−Q,−Q); w is the Eisenstein conjugate of v, so N(v)=N(w)=L=Q²−Q+1, and both are congruent to (1,0) modulo every p.
Set a'=a+v−w, b=a+v, b'=a'+v. The four points occupy distinct points in two fixed opposite residue cells. The three edges a b, a' b, a' b' attain L; a b' attains L'=N(2v−w)=7Q²−Q+1. Both labels are 1 mod every selected p. Add the distinct core points 0 to A and (Q,0) to B. They are different from all four strict-arm points, so the balanced 3+3 sets are disjoint. Each selected prime divides all five other mixed edges (and none of these four). The palette is primitive because gcd(L,L') divides 6Q², while L is odd, coprime Q, and L≡1 mod 3 (Q≡1 mod 3). Thus the nondividing congruence group requires two scalar labels where the ordinary two-common-neighbor cap only gives one; the 3-edge label attains the improved upper bound exactly. Four finite examples including Q=23,934,547 have complete palette size seven. This is a sharp obstruction witness, not a root construction; its radius is O(Q), not a subperiod asymptotic construction.

## Actual experiment and review

antipodal-search.js uses the union of previously saved centered candidate masks and their negatives, excluding zero, with three seeded 5000-step trials in each of six scopes. Choose one point from each occupied antipodal pair for A and put B=−A. The ledger includes every unordered sum (including the diagonal) since N(a+b)=N(b+a), and a second complete ordered-pair replay uses the exact alternate norm formula. All six best masks primitive with selected prime activity and nonuniversality, and improve prior matched unrestricted masks. However all six best masks lie on a single circle, so at most two targets per pinned label and K≥n/2; in fact a pin injects on the selected opposite color in each witness. These are finite positive palette reductions, not a route past the linear circle obstruction. The candidate pools and proposal budgets are worker-chosen; not full re-enumerations or globally optimal.

residue-graph-audit.js checks 54 configurations, 241920 complete mixed edges, 116946 actual labels, 234313 witnessed cell matches, 27669 shared-target pin pairs, and no forbidden C4. It reports 1949 strict label-conditioned C4 capacity improvements over the two-common-neighbor cap, but these use the already-attained label grouping. Its sum-of-ratios integer rounding is floating point and diagnostic only.

congruence-group-audit.js separately computes split products, then exact integer ceiling bounds from 114469 groups in 58 configurations, 241956 edges including four sharp 3+3 witnesses. Four strict residue-only palette lower bounds, all in the constructed witnesses (2→3, actual 7); none in the 54 larger masks. The independent BigInt norm replay checks all group residues against actual labels and their exact counts; no exclusions of actual palettes. The two algorithms share the mathematical wedge bound but group independently.

The finite witness and algebraic midpoint interfaces in CollisionCover.lean are research helpers only, not the full analytic proof. Same-worker mathematical review and separate arithmetic verification, not external review. Root remains open; no upstream filing.
