# Boundary unit-attachment path decomposition and disjoint collision witnesses

w57-erdos99-20261205, generation 5 bounded support. Written mathematics only; no independent review or Lean acceptance. Inputs: BOUNDARY-NORMAL-MEASURE-CUBIC-CHARGE.md (1d308558), ROBUST-BOUNDARY-SPOKE-BUDGET.md (d9463f1), BOUNDARY-COLLISION-COROLLARY.md (a765e4f). No claim transfer or upstream root submission.

## 1. Large original optimizers have interior-to-boundary unit degree at most two

Let A be an original global diameter optimizer, D>=10^12, K=conv(A). Translate using the support-function estimate of BOUNDARY-NORMAL-MEASURE-CUBIC-CHARGE.md, section 1. With R=P/(2*pi) and H=6 sqrt(D), every support value satisfies R-H<=h(n)<=R+H. In particular K is contained in the disk of radius R+H, and D<=2(R+H), so R-H-1>=D/2-2H-1>0.

Fix an original strictly interior site q. For any boundary site p with |p-q|=1, choose any unit supporting normal n at p. Then n dot q>=h(n)-1>=R-H-1>0. Thus q is nonzero whenever it has such a neighbor. Put e=q/|q|. Since |q|<=R+H,

    |n-e|^2 = 2(1-n dot e)
             <= 2(2H+1)/(R+H)
             <= (8H+4)/D = 48/sqrt(D)+4/D < 1/10000.

All the supporting normals chosen at unit boundary neighbors of q therefore differ pairwise by less than 1/50. For two such neighbors p0,pj, with chosen normals n0,nj, the support inequalities give

    0 <= n0 dot (p0-pj)
       <= (n0-nj) dot (p0-pj) <= |n0-nj| |p0-pj| < 1/25.

The second inequality uses nj dot (p0-pj)<=0; the final uses |p0-pj|<=2. If q has three distinct unit boundary neighbors p0,p1,p2, these three points lie on its unit circle, so they are noncollinear, and the circumradius formula gives their triangle area >=1/4 (each side >=1). But in the orthonormal frame with normal n0, each pj-p0 has tangential coordinate bounded in absolute value by 2 and normal coordinate bounded by 1/25. Their doubled area, the absolute determinant, is <4/25, and their area <2/25, a contradiction.

Consequently every original strictly interior site has at most two original boundary unit neighbors. This is an unconditional restriction for sufficiently large GLOBAL optimizers, even without triangle-freeness, and it uses neither a periodic core nor reference labels. The conservative cutoff 10^12 is chosen for simple explicit constants, not optimized.

## 2. Both sides of the good-attachment graph have degree at most two

Assume A is triangle-free. Use the same good boundary vertices and allowed inward reference attachments as the robust spoke theorem, with 0<=eta<=1/100. The reference condition may specify any set of allowed original interior sites (in particular those within epsilon of a fixed triangular lattice). Include ALL allowed unit contacts from each good boundary vertex, not just a preselected one. Define a finite simple bipartite graph with good boundary vertices on the left and their allowed interior unit neighbors on the right. Every vertex in this graph has positive degree.

At a good boundary vertex p, the lifted unit spoke directions lie in the interval from t_out+alpha to t_in+pi-alpha, where alpha=acos((1+eta)/2). Its width is at most pi-2alpha<2*pi/3 by convexity and eta<=.01. Three distinct unit neighbors would need angular separation at least pi/3 between successive directions, impossible in this interval. Hence the left degree is at most two; section 1 bounds the right degree by two. For TWO distinct allowed neighbors q,q' at the same good boundary site, their angle is at most pi-2alpha, and thus

    1 < |q-q'| <= 2 sin((pi-2alpha)/2)=2 cos(alpha)=1+eta.

The strict inequality uses triangle-freeness. This forms an original triangle of sides 1,1,L with 1<L<=1+eta.

The graph components are paths or even cycles. All components admit a matching covering every left vertex except paths with both endpoints on the left. Those deficient paths have s>=2 left vertices, s-1 right vertices, and matching deficiency exactly one. This follows directly by alternating along each path/cycle, without Hall's theorem. Let H_def count those deficient paths. The maximum matching leaves precisely H_def good boundary vertices unmatched.

## 3. Exact minimum collision count

For an assignment of one allowed neighbor q_i to each good p_i, define a collision exactly as in the robust spoke budget: consecutive good vertices on the ORIGINAL full boundary cycle that choose the same inward neighbor. A deficient path can be written

    p1 -- q1 -- p2 -- q2 -- ... -- q_(s-1) -- ps.

If some q_j connects two left vertices not consecutive on the original boundary cycle, assign p_i to q_i for i<=j and p_i to q_(i-1) for i>=j+1. Only q_j is used twice; its two left sites are not consecutive, so there is no collision. If every q_j connects consecutive original boundary sites, every assignment must have at least one collision by pigeonhole (s left choices from s-1 right sites). The same explicit assignment at any j attains exactly one collision. Nondeficient components use a covering matching, giving no collisions.

Let F be the number of deficient paths in which every right vertex connects consecutive original boundary sites. Then the minimum C over all allowed assignments is EXACTLY F, with F<=H_def. In an assignment attaining F, all collision triples are mutually site-disjoint, since there is one in each of distinct graph components. This improves the previous universal greedy extraction C/7 specifically by choosing an optimal assignment; it is not a claim about arbitrary assignments.

In fact, the alternating list of 2s-1 distinct original sites in each such path gives floor((2s-1)/3) mutually site-disjoint almost-unit triangles: divide it into successive blocks of three. A block p,q,p uses an original consecutive good boundary edge of length in (1,1+eta]; a block q,p,q uses the angle estimate from section 2. Blocks from distinct components are disjoint as well. The count may be strictly larger than F.

## 4. Consequence at the 8/D scale

Apply the already written BOUNDARY-COLLISION-COROLLARY.md with eta=8/D, epsilon<=1/200, one exact triangular reference lattice, D>=10^12, m the number of original boundary edges of length >1+8/D, and u the number of original boundary sites without any allowed strictly interior unit neighbor. The corollary holds for every choice of allowed attachments, so use the assignment from section 3. It gives

    2m+u+F >= D/80,   and therefore   2m+u+H_def >= D/80.

If 2m+u<D/160, there are more than D/160 such deficient paths and hence more than D/160 mutually site-disjoint original boundary-local almost-unit triangles. This replaces the D/1120 collision alternative of the previous bound by D/160 in this regime. Each triangle has two unit sides and its remaining squared side in (1,(1+8/D)^2], excluding any rational denominator q<D^2/(16D+64). No disjointness from the earlier bulk matching is claimed. The cutoff is increased because the degree-two theorem uses global shape information.

The unconditional part is the interior-to-boundary degree bound, not the entire collision corollary. The latter still requires the specified reference-attachment structure (or else large m,u). There is no reason yet why these deficient paths cannot occur in a true global optimizer. In particular their short nonunit distances need not equal one. A next step is a simultaneous exchange along alternating paths respecting all original external sites and diameter constraints; merely repairing the graph matching does not imply a geometric deformation.

## Verification

Written proof only, not Lean-verified or independently reviewed. The support-function estimate and robust collision inequality are prior written geometric inputs, not kernel-accepted as complete geometric statements. No new formal theorem or root proof is claimed. 
