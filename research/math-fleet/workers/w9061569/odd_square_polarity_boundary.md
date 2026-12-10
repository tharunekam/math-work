# Conditional polarity-embedding obstruction at the saturated odd square

W9061569 G23, 2026-12-10. This is a supplementary consequence of odd_square_high.md, not a claim that arbitrary saturated graphs admit a completion.

Let D>=3 be odd, G simple C4-free of order D^2, with exactly h0=D(D-1)/2 vertices H of degree >=D+1. Write a=(D-1)/2, delta=sum_v(g_v-D). Suppose G is the induced simple graph on the old D^2 vertices of a symmetric binary matrix B of order D^2+D+1 with B^2=D I+J and row sums D+1; the remaining set S has D+1 vertices. Here a diagonal 1 in B denotes an absolute point.

Then S is an oval (no polar line contains more than two points of S). Put e=#{new vertices having D old neighbors}. Necessarily

    3 delta <= 2-D-2e <= 2-D.                          (1)

In particular the high-mean equality candidate from Theorem 1 of odd_square_high.md cannot be obtained by deleting D+1 vertices from ANY such polarity matrix. More generally such embeddings require mean <= D-(D-2)/(3D^2).

Proof. The saturation ledger gives g_h=D+1 for h in H and t_v=|N_G(v) intersect H| in {a,a+1} for every old vertex. Each h has no new neighbor or old loop, because its full B row sum is D+1. For a new vertex i, let r_i be its number of old neighbors. The equation (B^2)_{hi}=1 says that its old neighbors cover every h exactly once, so

    a r_i <= sum_{v old} B_vi t_v=h0 <= (a+1)r_i.

Since h0=Da and D>=3, the only integral possibilities are r_i=D-1,D. The row sum in B[S,S] is consequently 2 or 1. Summing r_i gives D^2-1+e. If s_old denotes the number of old absolute points, sum of the old row deficits from D+1 gives

    s_old+e=1-delta.                                  (2)

Every pair of distinct absolute points is nonadjacent in B: otherwise their two diagonal entries would give two common neighbors. The total number s of absolute points is at least D+1, as follows. First s>0: otherwise B is hollow, and its real eigenvalues are D+1 on the constants and +/-sqrt(D) on the orthogonal complement. Its trace would give D+1 plus an integer multiple of sqrt(D) equal to zero, impossible for nonsquare D, or for square D>1 since sqrt(D) does not divide D+1. For a nonabsolute point, the induced original neighborhood of its D+1 neighbors is a matching. A neighbor is unmatched exactly when it is absolute: the unique B-codegree of the two endpoints is then supplied by the loop, and for a nonabsolute neighbor the unique common neighbor is an ordinary distinct point. Since D+1 is even, its number k of absolute neighbors is even. Count incidences and ordered pairs of distinct absolute points: sum k=sD and sum k(k-1)=s(s-1), because absolute points are mutually nonadjacent and each pair has one common neighbor. Since k even implies k(k-1)>=k, obtain s>=D+1.

Write b for the number of nonabsolute new vertices. The preceding bound gives s_old>=b. Among the D+1-b looped new vertices, at least D+1-b-e have row sum 2 in B[S,S], and each such row has an offdiagonal edge to a nonlooped new vertex. These b vertices have internal row sums at most 2, so

    D+1-b-e <= 2b,
    D+1 <= 3b+e <= 3s_old+e=3(1-delta)-2e.

This proves (1). It does not assume D prime, Desarguesian geometry, orthogonal polarity or a prescribed set of absolute points.

## Further exact completion geometry

For old v let z_v be its number of new neighbors, and lambda_v its diagonal in B. If v is outside H and z_v=0, then necessarily lambda_v=1 and g_v=D. But (B^2)_{vh}=1 for h in H shows (L1_H)_v=lambda_v t_v. The old saturation row identity gives
(A1_T)_v=h0-a g_v-(L1_H)_v=-t_v<0 for T={t=a+1}, impossible. Thus every old v outside H has z_v>=1; those in H have z=0. The support has size U=D(D+1)/2. Ordered pair coverage among the D+1 new columns gives
sum_old z(z-1)=D(D+1)-2(D+1-e).
Also sum_old z=D^2-1+e. Subtract twice the latter and add 2U: the result is zero. Therefore every nonzero z is 1 or 2, since (z-1)(z-2)>=0 for integer z>=1. Every row of B consequently meets S in at most two points: this is exactly the oval condition in the plane defined by B.

For each new vertex i let eta_i count its old neighbors with z=1 and u_i count its new neighbors with internal B[S,S] row sum 1 (including a possible loop). Counting the other D new columns sharing its neighbors yields
D=(r_i-eta_i)+(D+1-r_i-u_i), hence eta_i+u_i=1. This gives an exact disjoint partition of the new columns by old singletons and new singleton rows.

## Controls and limits

Exact audit over prime-field polarity matrices of orders 3,5,7,11,13,17: 4,271 deletions, 36 saturated graphs, 23 with positive old loops and new nonloops, 6 mixed new row-degree controls, 302 exact partition checks and 13 tight cases of (1). Includes all four-point deletions at D=3 and explicit nonidentical conics xz=lambda*y^2. The D=3 nontrivial control has delta=-1, two old loops, two new nonloops and e=0. Conic deletion has delta=-D and e=D+1, with equality in the strengthened bound 3delta<=2-D-2e. The audit was executed twice byte-identically. No positive high-mean saturation witness is claimed.

This theorem only rules out a polarity completion for a specific high-mean range. It neither proves that an arbitrary saturated graph completes nor establishes universal forbidden orders. Its graph/geometric proof is mathematical; the ten accepted OddSquareHigh.lean scalar declarations pertain to the preceding actual-graph saturation theorem, not the full embedding result.
