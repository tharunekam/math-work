# Bounded-hole clique packings: odd-component budget and infinite two-hole separators

Continuation of the G23 saturated one-hole exclusion, not a replay of its reversal quotient. W103 rounded cuts and W18 centered estimate retain their attribution. This note is an auxiliary graph theorem and an infinite prescribed-leave separation from PSD and all rounded indicator cuts, not a proof of the Ramsey root.

## The actual-graph theorem

Let G be simple and C4-free with minimum degree d, where d is even and d>=2. Suppose N=d^2+h, 0<=h<d-1, and the leave L contains d disjoint cliques T_i of size d. Let C be their union and H its complement. Define F on C by retaining exactly the leave edges joining different cells. Write X=N_G(H) intersect C. Then:

1. Every covered vertex has original degree d.
2. Every odd-order connected component of F contains at least one vertex in X. In particular the number o(F) of odd components is at most |X|<=hd.
3. Every F-degree is at most h. If h=2, F has a matching covering at least d^2-|X|>=d^2-2d vertices. More precisely its maximum matching misses exactly o(F) vertices.

These conclusions hold even when the uncovered vertices have higher original degree. For any h the parity conclusion also holds if covered regularity is assumed directly instead of h<d-1.

Proof: for v in T_i, ell_v>=d-1, while ell_v=N-1-sum_{w~v}(deg(w)-1)<=d^2+h-1-(d-1)deg(v). If deg(v)>=d+1 this contradicts h<d-1. Thus deg(v)=d, and the exact leave-degree formula gives ell_v<=d+h-1, so its cross-cell leave degree is at most h. Each original neighborhood meets any leave clique in at most one vertex. A covered vertex outside X therefore meets each of the d cells exactly once, in particular its own cell once.

Let B=G intersect L be the graph of original edges in no triangle. In a C4-free graph the original neighbors of any vertex induce a matching (two edges sharing a vertex would produce a four-cycle). Consequently deg_B(v)=deg_G(v)-2 times the number of triangles containing v, and is even on C. Put D=B intersect F. For covered v let a_v be its number of original neighbors in its own cell (0 or 1), and b_v its number of original-and-leave neighbors in H. Then deg_D(v)=deg_B(v)-a_v-b_v, so
    deg_D(v) = 1 + (1-a_v+b_v) (mod 2).
The parenthesized defect is zero at every v outside X. On any F-component K, every D edge incident to K stays inside K. Summing degrees gives the sharper exact parity identity
    |K| = sum_{v in K}(1-a_v+b_v) (mod 2).
Thus every odd-order K contains a distinct marked vertex in X. A hole has at most one original neighbor in each cell, so |X|<=hd. If h=2, F is a disjoint union of paths, cycles and isolated vertices; each admits a matching missing exactly its order mod 2. This proves all assertions. For h=0 the same identity excludes a saturated square packing (all F vertices isolated, X empty).

## Infinite prescribed regular leave profiles that pass PSD and W103 rounded cuts

For m>=2 set d=3^m-1 (even, d>=8), N=d^2+2. Label d cells of size d by nonzero vectors of the affine space F_3^m. Let P be the antipodal permutation i -> -i, a fixed-point-free involution. The affine lines not through the deleted origin decompose all label-pairs except antipodal pairs into triples: two nonantipodal labels i,j have unique third label -i-j, which is nonzero and distinct. Duplicate each such triple, and for each copy use one new vertex from each of its three cells to form an external triangle. Each label occurs in d-2 such copied triples. Hence each cell has exactly d-2 triangle vertices and two remaining special vertices, one in each of two layers.

For each antipodal label pair and each layer, match the two special vertices across the cells. Add holes z_0,z_1 joined to each other, with z_a adjacent to all special vertices of layer a. Add all within-cell clique edges. The resulting L is simple and (d+1)-regular. Each covered vertex has exactly two external leave neighbors; they lie in distinct other cells or holes. Every pair of distinct cells has exactly two cross edges; every hole has exactly one neighbor in each cell. The covered cross-cell graph F consists of d(d-2)/3 disjoint triangles and d disjoint edges. For d>8, its odd-component count exceeds 2d, contradicting the actual-graph theorem. These prescribed leaves are not claimed to admit a symmetric binary Gram factor.

### Exact PSD certificate for all m

Let U be the N by d matrix of cell indicators (zero at holes), E the external adjacency including holes and their mutual edge, and I_H the diagonal projector on the holes. Then L=UU^T-I+I_H+E and the required regular Gram matrix is
    Q=(d-1)I+J-L=V-UU^T,   V=B+J,  B=dI-E-I_H.
B is positive definite: each triangle block has eigenvalues d-2 and d+1 (twice); for special vertices each layer has block dI-P positive definite. Eliminating those layers gives the 2-by-2 hole Schur block with diagonal d-1-d/(d-1), off-diagonal -1, and minimum eigenvalue d-2-d/(d-1)>0.

It remains to verify U^T V^{-1} U <= I. For sum-zero label vector x, B^{-1} Ux has zero total sum: on triangles it is x_i/(d+1) plus the triple sum divided by (d+1)(d-2); on special layers it is (dI+P)x/(d^2-1); the hole coordinates are zero. These expressions solve the block equations directly and have total sum zero. Hence V^{-1} Ux=B^{-1} Ux. The triangle contribution to U^T V^{-1} U is
    (d-1)/(d+1) I + 2/((d+1)(d-2)) (J-I-P),
and the two layers contribute 2(dI+P)/(d^2-1). On the antipodal antisymmetric space the eigenvalue is 1. On the antipodal symmetric sum-zero space it is 1-4/((d+1)(d-1)(d-2)), strictly less than 1. On the constant label vector, V^{-1}U1 has entries 1/((d-1)(d-2)) on triangle vertices, 0 on special vertices, and -1/(d-1) on holes, as checked by multiplication. Its image under U^T is 1/(d-1) times the constant vector. These invariant spaces span the label domain; all eigenvalues are at most 1. Since V is positive definite, the Schur complement gives Q positive semidefinite. Its nullity is exactly d/2, from the antisymmetric space. Also Q1=d^2 1.

### Exact all-rounded-indicator-cut certificate

For any subset S of size s, the W103 rounded bound on 1_S^T Q 1_S is
    N q^2+(2q+1)r,  q=floor(ds/N), r=ds-Nq.
Equivalently the number of induced leave edges e(S) is at most
    ((d-1)s+s^2-N q^2-(2q+1)r)/2.
By Q1=d^2 1 and the transformation of a rounded vector y to d1-y, the bound for a subset is equivalent to that for its complement. Assume s<=N/2. Write s=kd+b with 0<=b<d. Since 2k<=d, q=k when b>=1 and q=k-1 when b=0,k>0. The resulting edge cap is
    k binom(d,2)+binom(b,2)+k(k+1)  if b>0,
    k binom(d,2)+k(k-1)             if b=0.
The formula gives zero at s=0.

For each fixed size s and selected-hole count p in {0,1,2}, choose an induced-edge maximizer S and, among these, maximize the sum of squared cell occupancies. A cell with occupancy strictly between 0 and d is partial. If two partial occupancies a>b occur, moving a selected vertex from the smaller to the larger gains a-b+1>=2 clique edges, loses at most two external edges, and increases the secondary objective. Thus all partial occupancies coincide. If at least two have common size b in [2,d-2], transferring two vertices gains four clique edges, loses at most four external edges, and increases the secondary objective. If at least two have size d-1, the number j of occupied cells is at most d/2, since (d/2+1)(d-1)>N/2 for even d>=8. In any such cell the total number of external incidences to selected vertices is at most 2(j-1)+p<=d<2(d-1). Some selected vertex therefore has at most one external selected neighbor. Moving it to another partial cell gains one clique edge, loses at most one external edge, and increases the secondary objective. Hence a maximizer has either at most one partial cell or all partial cells are singletons.

Case A: k full cells, one partial of size b (possibly zero), p holes. The total edge count is bounded by
    k binom(d,2)+binom(b,2)+k(k-1)+pk+binom(p,2)+min(2b,2k+p).
The last min counts external edges from the partial cell (two per vertex and two per other cell, one per hole). If 0<b+p<d, subtracting this bound from the required cap leaves
    bp+(2-p)k-min(2b,2k+p)>=0.
For p=0,2 this follows from one term of the minimum; for p=1 use b<=k or b>=k+1. If b+p=0 the cap is attained. For b+p>=d the only possibilities are (b,p)=(d-1,1),(d-2,2),(d-1,2). Subtracting the same bound from the edge cap yields respectively at least d-2-k, 2d-6-2k, and d-2, all nonnegative because k<=d/2 and d>=8.

Case B: k full cells, j singleton cells, p holes, with j<=d-k. The bound is k binom(d,2)+k(k-1)+pk+binom(p,2)+2j. If 0<j+p<d, the cap minus this bound is
    binom(j,2)+(p-2)j+(2-p)k.
For p=2 this is always nonnegative. For p=1, k>=1, it is nonnegative (the only negative j-term is -1 at j=1,2); for p=0, k>=2, it is nonnegative (the minimum j-term is -3). When k=0, the simple-graph bound e(S)<=binom(s,2) suffices. When p=0,k=1, only j=2 or 3 need refinement: each selected singleton has at most one external neighbor in the full cell and total external degree at most two. Thus the external edge count is at most floor(3j/2), which is at most binom(j,2)+2. When j+p=0 the full-cell cap is attained. Finally, for j+p>=d, the cap is at least (k+1)binom(d,2)+k(k+1); subtracting the displayed bound gives at least binom(d,2)-1-2d>=0. This completes the all-subsets proof.

In particular these regular leaves pass PSD and every W103 rounded cut, but for m>=3 are impossible as leaves of any simple C4-free graph of minimum degree d. No strict separation from every other previously derived obstruction is claimed; the Gram matrices are singular. The orders d^2+2 are a special near-square band, not unrestricted forbidden orders for each Ramsey offset c.

## Audit and limitations

The local exact Python audit (attached to this run) passed twice with byte-identical output: 154 genuine graph markings, 12928 vertex parity checks, 1219 clean vertices, 274 component checks, 84 positive odd components, 38 actual two-hole matching checks, 7 finite-field graphs, 43 exact rational inverse-vector checks, 20087 exhaustive d=8 occupancy checks, 893547 packed and 672603 singleton scalar checks, and 300 deterministic candidate indicator samples. Small genuine two-hole controls have d=2 and use known covered regularity directly, not the strict small-hole degree threshold. Larger actual field markings also use directly established covered regularity. The candidate dimensions are N=66,678,6402; odd component counts 16,208,2080 versus caps 16,52,160. The d=8 candidate is not excluded by this particular bound and no realization is claimed. Exact infinite PSD and all-cut arguments above are mathematical, not just samples. Source SHA256 11502411e73610619d059af42fce6bab84bdc5ba2a914c2e9452bf1427ae7a44; result SHA256 2c1473dfee3ac834b375200f07c9bbae5f2cedc512f2e921f5a40624100f2477. Local Git blobs 407c466bedac9a59a66342f356c1601566d7efd6 and b96c6ab16ffd327ecf8e703149427f19ea33d708.

Six auxiliary Lean statements in regular/BoundedHoleParity.lean were submitted to the existing pinned checker pattern. First run 48891745356 failed due to finite-sum binder scope; repaired in commit a2d273cb83876ade1b7bd8918951d44818e06028. Do not label them accepted until actual repaired compiler receipt is inspected. Full graph extraction, construction, PSD and compression proofs are mathematical.

## Accepted compiler receipt

The repaired run 48892197525, job 150361356739, completed successfully on 2026-12-11 at 22:49 UTC. All six declarations kernel-accepted. Command `lake env lean -o BoundedHoleParity.olean BoundedHoleParity.lean`; Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Lean commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Exit zero; only Classical.choice, Quot.sound, propext. Accepted source SHA256 aaad8e499cfb3425dcd4c0dc0adbd8b8d549ea21dca6e005ca3a4cb4e6da53ca; blob 19ac0412940b51aaded3613a058dc6c3c45f0554. Current and immutable source bytes match. All ten original G16 declarations also revalidated, with matching immutable/current source bytes. Actual receipt archive c8aa3062b894d3efa185f59bbf0db1a68dc0d3b2, verification/g23/bounded-hole-and-original-compiler-receipts.json.
