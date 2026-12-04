# Same-order edit localization and robust non-maximizers

2026-12-04, generation 2. Paper proofs and exact finite checks, not a root proof or new Lean certificate.

## 1. A general localization theorem

Let G be C4-free, on N vertices, minimum degree at least d, maximum degree Δ, and r=N-d(d-1)-1. Write A for adjacency, E for the zero-codegree graph on distinct vertices, and J for the all-ones matrix. The previously checked identities give A²+E=diag(deg-1)+J and maximum E-degree at most r. For a nonedge xy, let t(x,y) count three-edge simple paths. Every three-step walk across a nonedge is simple, and left multiplication of the identity by A gives

    t(x,y)=deg(x)-(AE)(x,y).

The commutator identity gives the same value with x,y exchanged. For 0<β<1, let h=floor((1-β)d)+1, assuming h≥2. Every x with xy a nonedge and t(x,y)<βd has at least h neighbors in E(y). Each pair of E(y) has at most one common G-neighbor. Hence at most floor(r(r-1)/(h(h-1))) such x exist for each y. Thus for r=O(d), low-path nonedges form a bounded-degree graph for each fixed β.

Now let H be any C4-free graph on the same vertex set (one may choose any relabeling). Put M=E(G)\E(H), F=E(H)\E(G), b=max degree of M, b'=max degree of F, S=vertices incident to M or F, α=|S|/N, L²=Δ-1+r. For each added edge xy, the t(x,y) original paths are edge-disjoint: common-neighbor uniqueness prevents repeated first or last edges; two opposite orientations of a middle edge would give two common neighbors of x,y; repeated oriented middle edges are the same path. A middle edge cannot be incident to x or y. All these paths must be broken by M. At most 2b are broken at their first or last edges. For τ>2b, every added edge with t(x,y)≥τ therefore has both endpoints with at least τ-2b G-neighbors in S (one distinct neighbor per middle-edge deletion).

Set z=1_S-α1. Then ||z||²=|S|(1-α) and ||Az||²≤L²||z||² by the matrix identity and |zᵀEz|≤r||z||² (apply 2|z_i z_j|≤z_i²+z_j²). If τ-2b>αΔ, the number of vertices having at least τ-2b neighbors in S is at most

    L²|S|(1-α)/(τ-2b-αΔ)².

Consequently the number of typical added edges F_typ={xy in F:t(x,y)≥τ} is at most half that bound times b'. For a nontrivial nondecreasing edit |F|≥|M|, |F|>0 and |S|≤4|F|, so

    |F_typ|/|F| ≤ 2 b' L²(1-α)/(τ-2b-αΔ)².

In the root range r=O(d), Δ=d+O(1) by local degree capacity. Taking τ=βd, b,b'=o(d), and α≤β-ε for fixed ε>0 shows all but o(1) of added edges must lie in the bounded-degree low-path graph. This is a necessary condition, not an impossibility claim.

If every nonedge has t≥τ, set δ=1-α and D=Δ-τ+2b≥0. When τ-2b≤αΔ, δ≤D/Δ. Otherwise the preceding inequality gives Δδ≤D+sqrt(2b'L²δ)≤D+Δδ/2+b'L²/Δ. In either case,

    1-|S|/N ≤ 2(Δ-τ+2b)/Δ + 2b'L²/Δ².

In particular when τ≥Δ-O(1) and b,b'=o(d), every nontrivial edge-nondecreasing move touches 1-o(1) of all vertices. This is a same-order result, not the previously recorded all-orders net edit-count theorem.

## 2. Explicit infinite family: robust but not edge-count maximizing

Let q=2^a≥8. On PG(2,q), let P be the simple orthogonal polarity graph with bilinear form B((x,y,z),(x',y',z'))=xx'+yz'+zy'. This form is nondegenerate. Distinct points' polar lines have exactly one intersection, hence codegree at most one even after excluding loops. Absolute points form the line A0={x=0}; absolute degree q, other degree q+1. Its pole p0=(1,0,0) is nonabsolute.

Choose p=(1,1,0), L=p^⊥={x=z}, and delete D=L union {p}. Then G=P-D has N=q²-1. Each retained v has exactly one neighbor in L (polar line distinct from L); no retained v is adjacent to p. Exactly q retained vertices are absolute; they have degree q-1, and all others q. Thus d=q-1, Δ=q, r=3q-4. The q-regular competitor P-(A0 union {p0}) at the same order has q/2 more edges. Both meet the identical minimum-degree threshold, so G is not a constrained edge-count maximizer.

For any nonedge xy in G and z in N_G(x), the candidate middle vertex w=z^⊥∩y^⊥ is unique. (z≠y.) If w=z or y, then z is a common neighbor of x,y, accounting for at most one bad choice. If w∈L, then w is the unique point y^⊥∩L, so z lies in x^⊥∩w^⊥, at most one choice because w≠x. The candidate cannot equal p (y∉L) or x (xy a nonedge). All other candidates give distinct simple paths. Therefore every nonedge has ≥q-3 paths. G is saturated and obeys the robust localization theorem with τ=q-3, L²=4q-5:

    1-|S|/N ≤ (6+4b+8b')/q.

If H also has minimum degree ≥q-1, its maximum degree is at most floor((q²-2)/(q-2))=q+2, and b'≤b+3. Hence the untouched fraction is at most (30+12b)/q. Even an arbitrary relabeling cannot make a nontrivial edge-nondecreasing comparison into a bounded-edit-degree move supported on a small fraction of vertices. This refutes a proposed bounded-local-exchange route to recognizing all non-maximizers. It does NOT give a counterexample to a structural theorem about genuine global maximizers.

## 3. Exact one-center obstruction, even with unbounded edit degree

Partition G by the unique L-neighbor: each group is z^⊥ minus {p} and its unique intersection with L for z in L, so has q-1 members. Distinct retained vertices have zero codegree precisely when they are in the same group or are adjacent in G with one absolute endpoint. Indeed the unique polar intersection may be deleted in L, cannot be p, and may equal an endpoint precisely when that endpoint is absolute and the pair adjacent. The cases are disjoint. The cross-group defect edges are bipartite between absolute and nonabsolute vertices, and are G-edges. Every vertex has at most one G-neighbor in each group: two would give two common neighbors in P (that vertex and the group's L point). This also handles p0, which has many absolute neighbors.

Fix u, B=N_G(u). The defect graph of G-u is E restricted to remaining vertices plus the clique on B, since old codegree was at most one. B meets each group in at most one. For a clique Q of this new defect graph of size≥4, either Q⊂B, or choose z in Q\B. Every other Q vertex lies in z's group or is a cross-group G-neighbor of z of opposite absolute class. There cannot be two cross-group neighbors: they are in distinct groups, same absolute class, so both must lie in B to be adjacent in the new defect graph, contradicting codegree≤1 for z,u. If exactly one such neighbor y exists, every other Q member in z's group must belong to B with y (y has only one cross-neighbor in that group, namely z). B meets the group at most once, giving |Q|≤3, a contradiction. Thus large cliques lie in one group or B, and their sizes are ≤max(q-1,deg_G(u))=deg_G(u).

Any rewiring of only u preserving C4-freeness needs its new neighborhood to be a clique in this new defect graph. It cannot increase the edge count, even without the min-degree constraint on H. So every graph in this family is a strict obstruction to one-center improvement, while a better feasible graph exists at the same order.

## 4. Two-center improvement: sharp limitation of the local obstruction

The local optimum does not extend to all two-center changes. Restore R={(1,0,1),(1,1,1)}, a matched nonabsolute pair in L. Choose t outside {0,1} and with t²+t+1≠0, possible for q≥8. Delete U={a=(0,1,t), b0=(1,t,t²)}. These are retained adjacent vertices; a is absolute, b0 is nonabsolute and b0≠p0. Their L-neighbors lie outside R, since their B-products with the two restored points are respectively (1,1+t) and (1+t,1+t+t²). Their common-neighbor count in P is zero (the polar intersection equals a).

Set G'=P-((D\R) union U), same order. Every surviving old nonabsolute vertex loses at most one neighbor, as U has zero codegree. Every surviving old absolute loses none: no absolute-absolute edges exist and b0 has unique absolute neighbor a (restriction of B to x'=0 is nonzero for b0). Each newly restored nonabsolute point loses only p from its P-neighborhood: its unique L-neighbor is its restored partner, and neither U point neighbors it. So min degree is at least q-1. The sum of P-degrees on the deletion set drops by one (replace two nonabsolute by one absolute and one nonabsolute). The number of edges internal to the deletion set stays unchanged: removing R loses two p-edges and the R-R edge, adding U gains two L-edges and U-U, no p-edge. Hence G' has exactly one more edge. Identify U with R by any bijection, fixing all surviving old labels: only edges incident to these two centers change, potentially linearly many per center. This fits the edit-degree bound and disproves stronger unrestricted two-center optimality.

A failed initial exchange deleting two absolute vertices loses two neighbors at p0 and need not preserve the threshold. The adjacent absolute/nonabsolute choice avoids that issue.

## 5. Verification and scope

Reproduce from run directory: python3 experiments/check_robust_local_maxima.py > /tmp/robust-local-maxima-checks.json; compare with committed experiments/robust-local-maxima-checks.json. Exact bitset codegree, simple path and exhaustive clique checks for q=8,16,32 confirm all assertions, including the two-center gain and higher-edge competitor. Source SHA256 13bd63fd314529e2f7e99142cf45853e581ccd976afccc18d6c802af4053cd45. Paper arguments above establish the infinite family and general bounds; the finite tests are an independent computational sanity check, not a proof of all field sizes. No independent agent review or new Lean checker was run. Existing 73 helper declarations are unchanged.

The root still requires witnesses at all sufficiently large orders for some fixed additive loss, or infinitely many infeasible orders for every fixed loss. This family has sparse orders and cannot settle either side. Genuine global constrained maximizers could have more structure; any attempt to derive it from local exchanges needs to address the bounded-edit localization theorem and the exact one-center barrier. Independent or substantially rewired constructions remain possible.
