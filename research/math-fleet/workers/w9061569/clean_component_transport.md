# Clean component transport, and exclusion of the degree-twelve boundary

G23 continuation. W103's rounded-cut attribution is retained. This is an actual graph-level restriction; the exact Ramsey root is not proved.

## General transport

Let G be simple C4-free, with d disjoint nonempty leave cliques (cells), not necessarily of equal size, whose union C consists of original-degree-d vertices. Write H=V\C, X=N_G(H) intersect C, and F for the cross-cell leave graph on C. A clean vertex is a vertex of C\X. For a clean connected component K of F that is r-regular, put b(v)=|N_G(v) intersect K| for v in C.

Then for every clean j,

    r b(j) = sum_{w in N_F(j)} b(w).

Proof: A^2=D-I+J-L. Since both original degrees are d, AL=LA on C x C. Let U be the cell indicator matrix (zero on H). Any original neighborhood meets each cell at most once; a clean covered vertex has d neighbors, hence meets every one of the d cells once. Thus [A,UU^T] vanishes on clean pairs, as does [A,I_C]. In L-UU^T+I_C, the entries on C x C are precisely F, and all hole contributions to the commutator on clean pairs vanish. Consequently sum_{w in F(j)} A[i,w]=sum_{w in F(i)} A[w,j] for clean i,j. Sum over i in K and use regularity of K.

For any connected induced subgraph J0 of F on clean vertices with adjacency spectral radius > r, no original edge joins K to J0 or to its F-neighborhood. Indeed r b|J0 >= F[J0] b|J0 componentwise. Multiply by a strictly positive Perron vector to get (r-rho) times a nonnegative inner product >=0, forcing b=0 on J0. The exact recurrence forces b=0 on every F-neighbor of J0. This observation does not require G regular outside C, fixed h, or uniform cell sizes. In particular, different-degree clean regular F-components have no original edges between them (apply the argument from the smaller degree to the larger).

For r=1 (a clean P2 component), the exclusion has a purely elementary proof: on any clean path of three distinct vertices a,b,c, the transport inequalities imply b(a)>=b(b), b(b)>=b(a)+b(c), b(c)>=b(b). All three are zero by nonnegativity; propagation along clean paths and to their F-neighbors follows from the recurrence. Thus a clean P2 cannot have original edges to any vertex in, or F-adjacent to, a connected clean induced component of size >=3. The neighbor counts for a P2 are binary because its two vertices have no common original neighbor. This is strictly stronger than the previous clean-run bound on F itself: it constrains original adjacency across components.

## Two-hole family: union capacity and complete d>=12 exclusion

Retain all hypotheses and notation of two_hole_packing_exclusion.md: even d>=4, N=d^2+2, d size-d disjoint leave cliques, X=marked covered vertices, p=total paths (singletons included), p0=clean P2 count, c=clean C4 count. Each clean C4 consumes a distinct dirty P4 with exactly two marks. Every other dirty component with x marks has size <=5x; interior clean runs have length <=4, end runs in paths length <=2.

Let S be the union of the p0 clean P2s, Y=N_G(S). Then S has no original neighbors in H. For any q with 1<=q<=p0, choose q P2s. The 2q original neighborhoods have total incidence 2qd. Each pair of neighborhoods intersects in at most one vertex, and the q P2 pairs do not intersect at all. The first Bonferroni lower bound gives

    |Y| >= 2qd - (binom(2q,2)-q) = 2q(d-q+1).

A new upper bound is

    |Y| <= 5|X| - d^2 + 4p - 2c.

Here is the component proof. For each P2 K, its count function b_K satisfies the clean recurrence with r=1. A run of >=3 consecutive clean vertices annihilates b_K on that run and its F-neighbors by the triple argument. An interior run of exactly two clean vertices a,b with flanking marks p',q' obeys b_K(a)=b_K(p')+b_K(b), b_K(b)=b_K(a)+b_K(q'); nonnegativity forces both flanking marks zero. An end run of length two similarly forces its adjoining mark zero (the endpoint has degree one). These zero restrictions hold simultaneously for every K and therefore for the entire union Y.

A dirty cycle with x marks and clean-run lengths l_i in [0,4] has deficit delta=5x-size=sum(4-l_i). Assign each mark to its following run. If l_i=0,1,2, at most 1,2,2 of this group are eligible for Y, respectively; if l_i>=3, none are. In every case the eligibility count is <=4-l_i. Hence |Y intersect component|<=delta. For a dirty path, assign each mark but the last to the following interior run in the same manner. The two end runs and the last mark have at most four eligible vertices: if the last run has length two then the last mark is ineligible, otherwise the two end runs have total length at most three. The end-run deficit 4-l_left-l_right is nonnegative. Thus |Y intersect component|<=delta+4, including a single marked vertex. A clean C4 is ineligible by the triple argument. Each clean P2 contributes at most two; each of the c assigned dirty P4s contributes at most four.

Remove the c clean C4s, their assigned P4s, and all p0 clean P2s. Remaining dirty components have total deficit

    delta' = 5(|X|-2c) - (d^2-8c-2p0)
           = 5|X|-d^2+2p0-2c.

There are p-p0-c remaining paths. Summing yields
    |Y| <= 2p0+4c+delta'+4(p-p0-c)
         = 5|X|-d^2+4p-2c.

At d=12, the previous equality theorem forces |X|=24, p0=p=12, c=0, and four clean vertices between each pair of marks on every remaining cycle. All these cycles and their marks are ineligible. Hence Y is contained in S of size 24. Each of its vertices has degree 12, with all neighbors in S; the disjoint second-neighborhood count requires |S|>=12*11+1=133, contradiction. Equivalently the union bound alone gives |Y|<=48, whereas choosing q=3 yields |Y|>=60. Together with the earlier d>=14 exclusion, no even d>=12 saturated two-hole packing exists.

At d=10, |X|<=20 if holes are leave-adjacent (l=1), otherwise <=19, and p=11-l. Therefore |Y|<=40, and q=3 gives |Y|>=48 if p0>=3. Consequently p0<=2. The previous accounting requires 100+2c<=5|X|+2p0, which forces l=1 and |X|=20 (if l=0 the right side is <=99; if l=1 but |X|<=19 likewise). In particular c<=p0. With p0<=2 the exact six surviving aggregate profiles (c,p0,delta') are
    (0,0,0), (0,1,2), (0,2,4), (1,1,0), (1,2,2), (2,2,0).
No existence claim for any of them.

All six profiles would be regular. Since |X|=2d, the holes have exactly d distinct covered neighbors each and no common original neighbor. If they were original-adjacent, both would have degree d+1; every marked covered vertex would have one such surplus neighbor, so its total leave degree is d (rather than d+1), and its F-degree is at most one. The 2d marked vertices exhaust the path-degree-deficit sum 2p=2d. Hence all paths have two marked endpoints, no singleton or clean endpoint, and every cycle is clean. No clean C4 is possible because its assigned P4 would require marked degree-two interiors. Each path has at most four interior clean vertices and thus length <=6, contradicting d^2=100>6d. So the holes are not original-adjacent and every vertex has degree d.

## Verification scope

The pinned checker for regular/CleanComponentTransport.lean covers nonnegative triple propagation, boundary propagation, exact three-run recurrence, and the small closed-set contradiction. Full graph extraction, spectral comparison and union accounting above are mathematical. Do not claim acceptance before the actual compiler receipt.

Local exact audit: 19 actual C4-free graphs, 3089 cell markings (including unequal/undersized cells for the general commutator), 232 clean-pair commutators, 514 transport rows including 274 positive, 26 clean P2s, 26 neighborhood-union checks, 6 actual two-hole union bounds. No actual P2 with a separate large clean component was found. Synthetic local controls: 16807 nonnegative five-entry profiles, 31160 feasible binary transport rows, 1970 large-run exclusions, 1646 dirty-component union caps (1582 positive, 24 tight). Exact arithmetic survivors at d=4,6,8,10,12,14 drop from 118,281,326,122,1,0 to 116,249,185,6,0,0. Two local Python executions were byte-identical. Audit source SHA256 2510aa946edd9b94b91b448db237947ccefa46005e5e696a0a0b2160171d3a71; output SHA256 535dbbdcf8b949171be531e4f5a204c4b53d6b2133dd9d3456d77e52f2b06121. Local controls do not assert genuine saturated large-degree realizations.

The canonical Ramsey root remains open. Even-degree saturated two-hole packings are now excluded for d>=12, but arbitrary witnesses, larger holes, odd d and imperfect packings remain outside this conclusion.
