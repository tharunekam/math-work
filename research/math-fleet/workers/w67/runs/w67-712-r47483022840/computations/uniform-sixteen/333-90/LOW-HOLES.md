# Eight-hole exclusion at E333/A90

Consider a tetrahedron-free sixteen-colour template with 333 ordinary triples, 90 arcs and h additional missing triples without a fork. A blank pair has no arc. A clean triangle consists of three blank pairs whose triple is ordinary. Let d_i=6+u_i denote outdegree, b_i blank degree, h_i incident holes, D_i=62+g_i ordinary degree and Q_i=u_i(u_i+1)/2. The signed incoming sum is w_i. Counting ordinary triples and fork triples gives

    Σu=−6, Σu²=40−2h, ΣQ=17−h, Σg=7, Σb=60,
    w_i=5b_i−17−h_i−Q_i−g_i.

For h≤9 use the hereditary thirteen-point cap 171 and its fourteen- and fifteen-point consequences 217 and 271. In particular g_i≥0. The published seventeen-point ordinary cap 405 gives g_i≤4−u_i by cloning i. Since the sum of u on incoming neighbours is at most the sum of their Q, 5b_i≤34+g_i−(h−h_i). Hence b_i≤8. Cloning i then produces at least 90+15−8=97 arcs, which excludes ordinary count 405 by the seventeen-point E405 arc cap 96. This sharpens the bound to g_i≤3−u_i. If two vertices cover all the holes, their blank degrees sum to at least 30−14=16 by the hereditary fork-covered pseudoforest bound. Both must have blank degree eight and each would consume g_i≥6. This exceeds total seven. Thus h≥3, each h_i≤h−2, and the sharper bound gives b_i≤7. Blank degree zero would require w_i≤−17, whereas the total negative mass is at most (6+√(16·40))/2<16.

Put P_ij=8+g_i+g_j−codeg(i,j), the slack in the fourteen-point cap. It is nonnegative. Its row sums are 3+12g_i, and the total on unordered pairs is 66. Thus for any S its internal sum P(S)≥3|S|+12g(S)−66. For a clean triangle T, write d for its number of double holes (two members of T), l for its sum of incident hole degrees, and K=l−d for the number of holes meeting T. Write r_v for the number of arcs v sends into T. Every v sends at least two unless it participates in a double hole, in which case its row may have any value 0 through 3. Let L=ΣC(r_v,2). Then P(T)=2g(T)−18+d+L. The thirteen-point cap implies P(T)≥g(T)−1 by inclusion-exclusion for the three deletions. Consequently

    d+L≥max(18−2g(T),17−g(T),10g(T)−39).

For a maximal packing of k disjoint clean triangles, let S be their union, D the sum of their double-hole counts, K the number of holes meeting S and z the number of blank pairs joining different packed triangles. On the 16−3k remaining points the blank-edge bound is 15−3k+h−K. Indeed a restriction containing no hole and no clean triangle has a blank forest by the published blank-cycle characterization. The hereditary forest lemma then gives e≤n−1+t with t designated triples. Applied here, the t designated triples are the holes disjoint from S. Counting the thirty blanks, including the three inside each triangle, implies b(S)≥15+6k−h+K+z.

For T with d double holes set ℓ(T)=Σ_v(r_v−2)+2d. This is nonnegative, allowing each exempt outsider any number of arcs and counting an additional two units for each repeated exemption. The indegree sum on T gives b(T)+u(T)=1+2d−ℓ(T). Every unordered pair of packed triangles has nine cross pairs. Its contribution to z+Σℓ is nonnegative and odd, since it is nine minus twelve plus twice the number of corresponding double holes. Thus z+Σℓ≥C(k,2). As K≥D and D≤h,

    u(S)≤2h−15−5k−C(k,2).

For h≤9 the packing cannot be empty, since the hereditary forest bound would give 30≤15+h. Compare the last inequality with Σu=−6 and Σu²=40−2h. For h≤7 any k≥2 is impossible, and for h≤5 even k=1 is impossible. For h=8,9 any k≥3 is impossible. These comparisons follow by minimizing the integer sum of squares on S and its complement separately, using entries as equal as possible on each side.

For k=1 the forest bound requires b(T)+h−K≥21. Run `node triangle-projections.js`. The code enumerates all signed degree histograms and endpoint triples, applies the exact incoming count and signed-weight equations, and maximizes L by dynamic programming over the signed outsider histogram. It admits every row size 0..3 and requires the number of rows of size below two to be at most d. No singleton packing survives for h≤9.

For h=8 and k=2 the inequality forces u(S)=−10. A smaller sum would require at least 21 squared units on its six members, and five more units on the exterior, exceeding the budget 24. The slack identity is

    2h−26−u(S)=(h−D)+(K−D)+(z+Σℓ−1)+forestSlack.

All four terms vanish. All eight holes meet one of the two triangles twice. The exterior W has ten points and nine blank edges. The nine cross pairs have 9−z arcs. Their excess is 2X−3−z if X double holes are internal to S, so X=2 and all excess is spent in the cross pairs. Here X≥2 since eleven or ten required cross arcs would exceed nine when X≤1. Every exterior point sends either two arcs to a triangle or zero if it participates in a double hole of that triangle. All exemptions are distinct within each triangle. Enumerating six signed integers of sum −10 and ten of sum 4 with total square sum 24 gives the four multisets at the start of the eight-hole enumerator.

Run `node health8.js`. The 168 possible labelled cross restrictions determine cross outdegrees c_i, cross predecessors and the two internal double-hole centres. For each triangle T, enumerate d=2..6 (the previous triangle projection gives minimum two) and the degrees and two exemption flags of the exterior vertices. The other triangle has 8−d double holes. These data determine b(T)=1+2d−u(T)−ℓ(T). Its total incident hole count is 2d plus the number of internal holes with their singleton in T. The signed incoming sum from the opposite triangle and exterior determines g(T) via the local identity. Check the bounds on P(T) above. For S itself, the exact sum is

    P(S)=5g(S)−90+Σ_{v∈W} C(r_v(S),2)+Σ_{i∈S} C(c_i,2)
         +12+Σ_{i∈S} c_i(5+u_i).

The hole correction 12 counts six holes with two marked members once and two internal holes three times. The last term counts forks centred at the source of each internal oriented pair. Use P(S)≥12g(S)−48. The checker also applies the hereditary H0 ten-point cap 72, which removes zero cases here and can be omitted. The four multisets leave respectively 0,0,36,0 cases.

For each surviving triangle enumerate the number of its d double holes omitting each marked endpoint. This determines the individual hole counts including cross singleton incidences. For each endpoint enumerate b_i and g_i. Its remaining incoming count and signed weight must be achievable among the nonexempt exterior vertices. For two endpoints j,k, the number of common exterior predecessors is exactly n_eligible−in_W(i), with i the third endpoint, since every eligible row uses exactly two targets. Add the common predecessors in the other triangle. If C_jk is the resulting count and H_jk the number of holes omitting i, the exact pair identity gives P_jk=g_j+g_k−6+C_jk+H_jk. Require every P_jk≥0 and the two incident triangle slacks to sum to at most 3+12g_i. All 36 fail. Thus h≥9 in the E333/A90 case.

The small-order executable `node small-order.js` independently regenerates all six ordinary E36 types at eight points and all ordinary E53/E54 types at nine. Their minimum hole counts give H≤1 ⇒ E8≤35 and H≤2 ⇒ E9≤52. The first script starts with all five-point edge masks and extends only from maximum deletions. These auxiliary checks are independent of the endpoint computation.
