# Actual-graph 5/6-cycle parity obstruction (G26 continuation)

This strengthens the preceding mod-four diagonal lift by replacing the odd-walk support counts with exact cycle and degree incidence data. The result works for actual regular and irregular C4-free graphs at any order, without prescribing a leave matrix. It does not prove that every near-band graph fails the condition.

Let G be simple and C4-free, A its adjacency matrix, d_v its original degree, T_v the number of triangles containing v, C5_v and C6_v the numbers of unoriented simple 5- and 6-cycles containing v (not necessarily induced). Set U(v)={w != v : A²_vw=1}, S_j(v)={w : A^j_vw odd}, e_j=|S_j|, and t_j the number of original unordered edges inside S_j. Write a triangle edge for an original edge belonging to a triangle. In a C4-free graph the neighbors of each vertex induce a matching, and every original edge belongs to at most one triangle.

## 1. Exact pair-of-three-walks ledger

For every vertex v,

    sum_w binom(A³_vw,2)
    = T_v(2T_v-1)
      + sum_{w~v} binom(d_v+d_w-1,2)
      + C6_v
      + 2 sum_{a~v, va triangle edge} (T_a-1).       (1)

Proof: when w=v, A³_vv=2T_v. For w adjacent to v, every length-three walk from v to w backtracks, since a simple length-three path followed by wv would make a four-cycle. There are d_v+d_w-1 such walks (the walk vwv w is counted by both backtracking descriptions). For distinct nonadjacent v,w, every length-three walk is a simple path. Two distinct such paths cannot share their first internal vertex or their last internal vertex, since the remaining two-edge paths would give a four-cycle. If they have disjoint interiors their union is a simple six-cycle, with v,w opposite; this is a bijection between such unordered path pairs and the six-cycles through v, taking the unique opposite w.

If the two paths meet internally at a crossed position, they have form v-a-b-w and v-c-a-w up to exchanging the paths. Both crossed positions cannot occur because then v,w would share two original neighbors. Exactly one crossed position occurs precisely for two triangles v-a-c and w-a-b with common center a and otherwise disjoint vertices. The matching inside N(a) gives a unique partner c for v. For each other triangle at a there are two choices of w, each yielding exactly one unordered path pair. Conversely these choices give valid distinct nonadjacent v,w (an edge vw would produce a four-cycle). Thus the last term of (1) is exact and even.

For any nonnegative integer m, (m mod 2) = m - 2 binom(m,2) modulo four. Summing the identity over row A³ and using (1),

    e3(v) = (A³ 1)_v
      - 2[T_v+C6_v+sum_{w~v}binom(d_v+d_w-1,2)] mod 4.    (2)

The crossed-triangle contribution vanishes modulo four.

## 2. Exact second-power induced-edge ledger

Let W_v=sum_{w~v, vw triangle edge} d_w. Then

    t2(v) = C5_v + (A T)_v + W_v - 5 T_v
              + 2 T_v (d_v mod 2).                        (3)

Proof: U(v) is a disjoint union of the branches N(a) minus {v}, for a~v, by unique common neighbors. S2(v)=U(v) plus v precisely when d_v is odd. Edges with both endpoints in the branch of a correspond to triangles at a not involving v. Their total is (A T)_v - 2T_v.

For an edge xy between branches of a,b, the walk v-a-x-y-b-v is a simple 5-cycle except when x=b or y=a. Every simple 5-cycle through v gives exactly one nondegenerate edge between distinct branches, since the branches are unique. The degenerate edges arise from a triangle v-a-b, in which b lies in branch a and a lies in branch b. There are d_b-1 edges from b to the branch of b and d_a-1 from a to the branch of a, with ab counted twice. Thus each such triangle contributes d_a+d_b-3 degenerate edges. There is no double count between distinct triangles at v because N(v) induces a matching and the branches are disjoint. The total is W_v-3T_v. Finally, if v belongs to S2 it has exactly 2T_v original neighbors in U(v). Adding all four contributions proves (3). In particular,

    t2(v) = (A T)_v + T_v + C5_v + W_v mod 2.        (4)

## 3. Regular graph consequence: a three-column cycle test

If G is d-regular, the binomial-neighbor term in (2) is d(2d-1)(d-1), which is even. Also W_v=2dT_v. Hence

    e3(v) = d³ - 2(T_v+C6_v) mod 4,
    t2(v) = (A T)_v+T_v+C5_v mod 2.

Both e1=d and e2=d(d-1)+(d mod 2) are constant. If a monic integral sextic f annihilates A, let a3,a5 be the parity of its cubic and quintic coefficients. Its diagonal mod-four ledger from the preceding ParityLift milestone implies e3+2(a5 t2+a3 T) is constant modulo four, because all other even-power diagonal terms are constant. Therefore

    C6 + (1+a3+a5) T + a5(A T+C5) is constant mod 2.

Equivalently the following necessary condition holds for every regular C4-free graph with at most six distinct adjacency eigenvalues:

    C6 is in span_F2{1,T,A T+C5}.                         (5)

For triangle-free graphs it simplifies to C6 in span_F2{1,C5}. No assumption on triangle density or rational factor pattern is needed. If (5) fails, s>=7, because a monic annihilator of degree <=6 could be multiplied by a power of X to degree six. This is a purely combinatorial test; it does not require computation of a characteristic polynomial or the full binary matrix annihilator. It is only necessary, not sufficient.

## 4. Consecutive-degree irregular reduction

For degrees d,d+1, let u_v=d_v-d in {0,1}, h=A u, eta=d mod 2, and tau_v=sum_{w~v, vw triangle edge} u_w. Then e2 is exact:

    e2 = d(d-1)+eta+(d-2eta)u+h.

Indeed the disjoint branch count is sum_{w~v}(d_w-1) plus degree parity. For binary u,v,
binom(2d-1+u+v,2) equals d-1+u+v-uv modulo two. Summing this over a vertex's neighbors gives (1-u_v)h_v modulo two: the extra term (d-1+u_v)(d+u_v) is even. Also A³1=d³1+d²u+d h+A h. Thus (2) and (4) reduce to

    e3 = d³+d²u+d h+A h - 2[T+C6+(1-u)h] mod 4,
    t2 = A T+T+C5+tau mod 2.

Together with the prior two-span mod-four lift, these formulas express its even-diagonal obstruction entirely in terms of actual degree class incidence, triangle incidence, and five/six-cycle counts. They need not construct A³ or an adjacency characteristic polynomial.

## 5. Strict regular controls and limitations

Three genuine 3-regular C4-free controls (graph6 K?X@aISiCAAP, MCMaG`GWC?_K?P?a_, OIOCGOQGS?C`?ICCP?GIC, orders 12,14,16) each admit a full binary monic sextic matrix annihilator (respectively 2,1,1 residues). All fail (5), hence every integral sextic lift. The last is triangle-free and its 6-cycle parity is neither constant nor equal to 5-cycle parity plus a constant. These are strict regular separations, not nearest-band realizations. A 4-regular N=19 control made by deleting a high-vertex matching from the previously attributed Afzaly--McKay graph passes (5) but has no binary sextic matrix annihilator. The Petersen graph also passes (5) and has a small actual spectrum. The criterion is not necessary and sufficient, and no universal forbidden order is proved.

The exact cycle census independently tests (1)-(4) on actual graphs; the combinatorial injections and graph theorem are a mathematical proof, and the modular arithmetic extraction is formally checked separately. No external novelty or unrestricted Erdős 552(ii) solution is claimed.
