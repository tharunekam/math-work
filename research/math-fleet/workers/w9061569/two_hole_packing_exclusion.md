# Complete large-degree saturated two-hole packing obstruction

Strengthening of two_hole_opposite_transport.md and two_hole_clean_run.md, G23. This resolves the entire saturated two-hole family for even d>=14, with no regularity assumption on the two holes. It is not the canonical Ramsey root.

## Theorem

In the same setting (simple C4-free G, even minimum degree d>=4, N=d^2+2, d disjoint leave cliques of size d), write c for the number of clean cross-leave C4 components, p0 for the number of clean cross-leave P2 components, p for the total number of path components including singletons, X for the covered original neighbors of the two holes H, and l=1 if the holes are adjacent in the leave, 0 otherwise. Then
    d^2+4c <= 5|X|+2p <= 12d.
In particular no such graph exists for even d>=14. At d=12, any witness has c=0, l=1, |X|=24, p0=p=12, and every remaining component is a dirty cycle with exactly four clean vertices between successive marked vertices. The holes have disjoint original neighborhoods on the covered set, and each meets every cell in exactly one vertex. No existence assertion is made at d<=12.

## Proof

Covered regularity, max F-degree two, each original neighborhood meeting each cell at most once, |X|<=2d, p=d+1-l, and clean vertices having exactly one selected original edge in F are inherited from bounded_hole_parity.md and two_hole_clean_run.md. Let F denote the cross-cell leave graph. Recall the local commutation identity for two clean vertices x,y,
    sum_{w in F(y)} A[x,w] = sum_{w in F(x)} A[w,y].
Importantly this is true even for degree-one endpoints: [A,L] vanishes on covered entries because covered degrees are d; [A,UU^T] vanishes on clean entries because their original neighborhoods meet all cells once; [A,I_C] vanishes on covered entries. In E=L-UU^T+I_C, hole terms vanish on clean pairs since neither original neighborhood meets H. No F-degree-two assumption is required for this identity.

1. A clean endpoint followed by two more clean vertices on a path is impossible. Call them a,b,c. The selected original edge at a is ab, so A[a,b]=1 and A[b,c]=0 because b is also clean and has exactly one selected edge. The local equation on (a,c) has left side at least A[a,b]=1 and right side A[b,c]=0. This is a contradiction even when c is the other endpoint.

2. In a path or cycle of length at least six, five consecutive clean vertices of F-degree two are impossible. The alternating selected matching on the five vertices gives, in one of the two orientations, three alternate forward-selected vertices a,c,f in the consecutive segment p,a,b,c,e,f,g of the preceding clean-run proof. (If the first is backward-selected, reverse the five-vertex segment.) The three local equations force A[b,f]=A[a,g]=1 and hence the same forbidden original rectangle a-b-f-g-a. Thus every interior clean run has length at most four. The length-six case permits p=g, but the four rectangle vertices remain distinct. On a clean cycle of length 3 or 5, selected-edge parity already gives a contradiction.

3. Every clean path is P2: a clean singleton cannot have a selected F edge, and a longer clean path violates step 1. Every clean cycle is C4 by step 2 and parity. For a dirty path with x>=1 marked vertices, the two possible end runs of clean vertices have total length at most four by step 1, and the at most x-1 interior clean runs each have length at most four. For any interior run of length at least five its vertices have F-degree two and the preceding rectangle argument applies (the whole path then has at least seven vertices). Hence the dirty path has length at most 5x, including the singleton case. On a dirty cycle of length>=6, step 2 gives at most 4x clean vertices and again length<=5x. For dirty cycles of length at most five, length<=5x is immediate. Thus every dirty component has size at most five times its mark count.

4. The opposite-pair transport theorem assigns each clean C4 K to a P4 component with middle vertices j,j' each adjacent to exactly one distinct hole. Upgrade the earlier capacity bound to injectivity. Fix one of the two middle vertices j of any assigned path. It misses exactly one cell T_a since it has degree d, exactly one hole neighbor, and at most one neighbor in each cell. For each K assigned to this path, transport gave m_j=1, i.e. K contains a vertex x_a in that missed cell; the four cell labels of K are distinct. Since N(j) and N(j') split K into its two opposite pairs and j misses T_a, x_a is a neighbor of j'. But j' meets T_a at most once. Thus x_a is fixed for this path, and two distinct clean cycles (disjoint F components) cannot be assigned to it. The assignment is injective, each assigned P4 consuming two marks. In particular c+p0<=p.

5. Partition the d^2 covered vertices into c clean C4, their c distinct assigned dirty P4, p0 clean P2, and the remaining dirty components. The latter have at most |X|-2c marks, and by step 3 total size at most 5(|X|-2c). Consequently
    d^2 <= 8c+2p0+5(|X|-2c)
          =5|X|+2p0-2c,
    d^2+4c <= 5|X|+2p.
If l=1 then p=d and |X|<=2d, so the upper bound is 12d. If l=0 then the holes have exactly one common original neighbor, necessarily covered, and |X|<=2d-1. With p=d+1 the upper bound is 12d-3. The theorem follows. At d=12 all inequalities must be equalities, hence l=1,c=0,|X|=24,p0=p=12. All remaining components are dirty cycles of length 5x, so each clean run between marks must have length four. Each hole meets all cells because it has d covered neighbors. This proves the equality classification.

## Significance and remaining gap

All large even-degree saturated two-hole packings are now excluded, not only profiles with no P4. This subsumes the opposite-transport separator as a graph obstruction but the explicit positive-definite separator still proves strict separation from the listed matrix and earlier packing tests. The canonical Erdős 552(ii) root remains open: arbitrary near-Ramsey witnesses need not possess saturated leave-clique packings, and fixed-offset Ramsey orders are not restricted to d^2+2. No universal forbidden-order claim is made. W103's rounded-cut attribution is retained.

The auxiliary Lean module TwoHolePackingExclusion.lean contains the endpoint contradiction, clean-run arithmetic, injective factorization, and global accounting/equality consequences. Full graph extraction is mathematical; await the actual strict checker receipt.

## Equality refinement

At d=12 every clean P2 endpoint has leave degree d+1 (all its original neighbors are covered and hence have degree d), so exactly one leave neighbor is in H. All cycle vertices have F-degree two and no leave neighbor in H. Thus the total number of H-C leave edges is 2d. The exact two-hole leave-degree formula from two_hole_clean_run.md gives 2d-(d-1+e)(s_1+s_2) for this count because l=1. Therefore both hole degree surpluses vanish. Since |X|=2d, both holes have d covered neighbors and no original edge to each other. Any equality witness at d=12 would be regular.

## Verification

Strict checker run 48909158316, job 150419760123, succeeded on the first attempt. All seven public declarations in regular/TwoHolePackingExclusion.lean kernel accepted, source SHA256 7f723c3bd4a622ef9a8fdb4df8159c5f5a4578710306f379f218676f61bfb59f, blob 55d401856f6ecd96cdaa530d974031f19d0d2d42. Command lake env lean -o TwoHolePackingExclusion.olean TwoHolePackingExclusion.lean, exact pinned toolchain/dependencies, exit 0, permitted axioms only (assignment_injective has none); immutable/current bytes matched. Receipt c5277c4c9885b7cb331d155da33d6a3a0018f978.

Audit source dedd6477066727b0b0833d3181855d0017cf6c36, result a9c299638bd6b531222b8ee623b352efdf679abe; SHA256 0eec79e253101e637c8badf3dbfa285e4de8d6757bafbbee42863900174676cf and e165a9e9df27ecf762c971ab1b5a5023a531e8221a2e80f8deaf780f47e6e483. Exact local and archived Git blobs a3ae45215da910797fcb53065b22b706b8ddb699 and 46a8fff03ccdc982c71273cd349306659360c375 match. Repeat execution byte-identical. An initial archive JSON numeric-key ordering difference was corrected to reproduce Python's lexicographically sorted bytes, with no change in values. 72913 local binary restrictions, including zero clean-endpoint triples in P3--P6 and zero five-clean segments in P7 or C6; positive local P2, C4, marked-center P5 and four-clean-interior P6. 38 genuine d=2 two-hole packings with covered regularity, six actual clean P2 and 70 dirty components, no actual clean C4. 542759 aggregate arithmetic profiles d=4..36, exactly one surviving ledger at d=12 and none at even d>=14. These finite checks supplement the proof; the full graph extraction and equality refinement are not formalized.
