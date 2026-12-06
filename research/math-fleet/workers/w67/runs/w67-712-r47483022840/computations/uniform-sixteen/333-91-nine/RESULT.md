# Two clean blank triangles exclude up to nine holes at E333/A91

On sixteen colours, a tetrahedron-free mixed template with 333 ordinary triples and 91 directed pairs must have at least ten nonfork missing ordinary triples. Balancing the sixteen outdegrees gives at most twelve such holes. The calculation here therefore reduces this score pair to the three cases 10, 11 and 12.

## Local equations

Write d_i=6+u_i for outdegree, b_i for undirected blank degree, h_i for hole incidence, D_i for ordinary degree, and g_i=D_i−62. For the nine-hole range, the W67 thirteen-colour eleven-hole census gives E13≤171 and therefore E14≤217, E15≤271. Hence all g_i≥0 and Σg_i=7. The ordinary seventeen-colour cap 405, applied after cloning i with its allowed repeated-colour pairs, gives 333+D_i+d_i≤405 and g_i≤4−u_i. Counting forks and their incidences gives

    Σu_i=−5,  Σu_i²=29−2h,  Σb_i=58,
    s_i=9−b_i−u_i,  w_i=5b_i−17−h_i−u_i(u_i+1)/2−g_i.

Here s_i is the indegree and w_i is the sum of the deviations of its incoming neighbours. Here Σ_i u_i(u_i+1)/2=12−h, and the local bound u_i(u_i+1)/2+Σ_{j→i}u_j≤12−h follows by comparing u_j≤u_j(u_j+1)/2 at every positive u_j. Thus 5b_i≤29+g_i−(h−h_i). In particular b_i≤7. A cover of the holes leaves a hole-free blank pseudoforest; its cover cost Σ(b_i−1) must be at least 13. Two vertices cost at most twelve, so h≥3, every vertex misses ≥2 holes, and b_i≤6. In the h=3 case, the holes have to be pairwise disjoint. Choosing the lowest blank degree from each forces their sum to be at least 16. Some hole then has all three b_i≥6, forcing g_i≥3 at each of the three vertices, which exceeds seven. For h≥4 Cauchy gives Σ|u_i|≤√(16·21)<19, hence the total absolute negative deviation is ≤11 and 5b_i≥17−11. Consequently 2≤b_i≤6.

## Clean blank triangles

A clean blank triangle is an ordinary triple whose three pairs are blank. For such a triangle T let r_v count arcs from v into T. Unless there is an actual hole containing v and two members of T, r_v≥2 because the four-set must contain a missing triple. Every exempt outsider is allowed any r_v in 0…3. The triple has fixed totals Σr_v=Σ_{i∈T}s_i, Σu_v r_v=Σ_{i∈T}w_i. At most d outsiders are exempt when d holes meet T twice. Its total common-predecessor count is L=Σ_v C(r_v,2).

For any pair put P_ij=8+g_i+g_j−codeg(i,j). The fourteen-colour cap gives P_ij≥0. The thirteen-colour cap on removing T gives Σ_{ij in T} P_ij ≥ Σ_{i in T}g_i−1. A blank pair in T misses precisely one ordinary triple per common predecessor or incident hole. These inequalities yield d+L≥max(18−2G,17−G), where G=Σ_{i∈T}g_i.

Choose a maximal family of disjoint clean blank triangles. Its complement W contains no clean blank triangle. In W, every induced subset avoiding its actual holes is a forest: the W67 clean-cycle lemma excludes blank cycles of length ≥4, and every blank triangle would have to be one of the excluded holes. The designated-triple forest bound gives e(W)≤|W|−1+h(W) for nonempty W. In particular an empty packing would force 29≤15+h, impossible here.

For one selected triangle, write B=Σb_i, I=Σh_i, K for the number of holes meeting it, and d=I−K. The forest bound gives B≥20−h+K when the packing is maximal. Each outsider accounts for up to three double holes, so the count m of distinct exemptions satisfies ceil(d/3)≤m≤d. The program tries every permitted local degree atom on T and uses a dynamic program on the remaining outdegree multiset to check the totals of b_i, g_i and h_i.

For two selected triangles A,B, let d_A,d_B count holes meeting one twice and s_A=I_A−2d_A, s_B=I_B−2d_B. Write x for the count of AAB holes and y for ABB holes. The number K of holes hitting their union is at least d_A+d_B+max(s_A−y,s_B−x). If z edges across the two triangles are blank, the forest bound on the ten remaining vertices gives B_A+B_B≥26−h+K+z. The cross pairs permit at most nine arcs and require min(3,x)+min(3,y)≥2. For each triangle and fixed choices of x,y, the respective other triangle can supply 0…3 arcs from each of its three vertices. At most x (respectively y) may send fewer than two. The other ten vertices must supply the remaining exact arc count and signed weight, with at most d_A−x (respectively d_B−y) more exemptions. The dynamic program maximizes L subject to these totals, and tests both pair-codegree bounds. Its successful cross totals would also have to sum to between 9−z and 9.

The row computation gives d≥3 for h=4…8 and d≥4 for h=9. A hole can meet two disjoint triangles in at most one of them twice. Thus any packing has size at most two. The single and pair programs each return zero, as recorded in receipt.json.

## Reproduction

Run python3 run.py with a C++20 compiler. The program rebuilds each executable in a temporary directory, reconstructs all rows from the local equations, and compares the complete roster hashes and counts with receipt.json. The native certificate is finite and specifically addresses E333/A91 with h≤9. The unrestricted Lean problem remains open.
