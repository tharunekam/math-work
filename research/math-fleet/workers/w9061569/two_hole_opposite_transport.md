# Two-hole opposite-pair transport and forced four-vertex paths

G23 continuation of two_hole_clean_run.md. This is a graph-family obstruction, not the canonical Ramsey root. W103's rounded-cut attribution is retained.

## Theorem

In the even-degree saturated two-hole setting of two_hole_clean_run.md (d>=4, N=d^2+2, d disjoint d-vertex leave cliques, covered set C, holes H, cross-cell leave F, X=N_G(H) intersect C), every clean four-cycle component K of F has four distinct cell labels. Its two opposite vertex pairs have unique original common neighbors j,j', respectively. These neighbors are precisely the two middle vertices of a four-vertex path component of F, and each is adjacent in G to exactly one hole, with the two holes different. In particular the path is uniquely assigned by K. If p4 counts four-vertex path components of F, and c4 counts clean four-cycle components, then
    2 c4 <= (d-1) p4,
    d^2-19d-7 <= 4 c4 <= 2(d-1) p4.
The first inequality is slightly weaker than c4 <= floor((d-1)/2) p4, which also holds. If p4=0 there are no clean four-cycles, so d^2 <=19d+7. In any such profile with all cross-cell components C4 or P2, every C4 requires a marked vertex.

### Proof

Covered regularity, maximum F-degree two, and |X|<=2d are inherited. For any cell T, the d original neighborhoods of its vertices are disjoint and each has size d. Their union misses exactly two vertices. If two opposite vertices a,c of a four-cycle share T, the other two vertices b,e lie outside T and have zero common original neighbors with a,c. Their degree is d and their neighborhoods intersect at most d-2 of the d disjoint neighborhoods of T, at most once each (C4-free). Therefore both N_G(b) and N_G(e) contain the same two missed vertices, impossible. Adjacent vertices of F cannot share a cell by definition. All four labels are distinct.

The opposite pairs of K are in different cells and have no F-edge between them (K is a component), so each has exactly one common original neighbor. These two witnesses are distinct, since no vertex can be adjacent in G to two F-adjacent vertices. They are covered, as all vertices in K are clean. For each covered j put b_j=|N_G(j) intersect K|. The F-adjacent pairs in K have no original common neighbor, so b_j<=2 and b_j=2 occurs at exactly those two witnesses.

Let U be the cell incidence matrix, E=L-UU^T+I_C. As in the preceding note, [A,L] vanishes on C x C, [A,I_C] vanishes there, and each row of AU indexed by K is all ones. For x in K and j in C the E-row of x consists of its two F neighbors, while the E-column of j consists of its F neighbors and possible hole-leave neighbors; the latter contribute zero because x is clean. Thus
    sum_{w in F(x)} A[w,j] - sum_{w in F(j)} A[x,w] = 1 - (AU)[j,cell(x)].
Sum over x in K and use its degree two in F to obtain the exact transport identity
    2 b_j - sum_{w in F(j)} b_w = m_j,
where m_j is the number of the four distinct cell labels missed by the original neighborhood of j. As j has degree d and meets any cell at most once, 0<=m_j<=|N_G(j) intersect H|<=2.

If b_j=2, at least one of its F-neighbors must have b<2 (or it has at most one F-neighbor), since exactly two covered vertices have b=2. In particular m_j>=1. Both witnesses therefore have a hole neighbor. At most one covered vertex has two hole neighbors, by C4-freeness of G. Choose the witness j with exactly one hole neighbor. Then 4-sum b_w=m_j<=1 requires j to have two F-neighbors with b values 2 and 1 (since at most one other b=2). So j' is F-adjacent to j. F adjacency forbids any common original neighbor, so the marked witnesses meet different holes and each has exactly one hole neighbor. The same argument for j' gives its second F neighbor of b=1. These second neighbors are distinct since a shared one with b=1 would have m=2-2-2<0. Each has no further F neighbor: its recurrence forces any further neighbor to have b=0, but the recurrence at a vertex with b=0 forces all its F-neighbors to have b=0. Hence the path is exactly P4, with b values 1,2,2,1. The two internal m values are both 1 and the endpoint m values zero.

For a fixed assigned P4, its middle vertex j has one original hole neighbor and at most d-1 covered original neighbors. Each assigned K consumes two distinct covered neighbors of j, and the K are disjoint. Hence c4 <= floor((d-1)/2) p4. The preceding concentration bound gives 4c4>=d^2-19d-7. This proves all assertions.

## Infinite positive-definite prescribed separators passing all earlier packing tests

Use d=2*7^k, k>=1. Index d labels by (point,bit), point in F_7^k, bit in {0,1}; antipodal P toggles the bit. We give an explicit group-divisible 4-block decomposition of all non-antipodal label pairs. For each affine line of seven points, enumerate its points by 1,...,7 (any fixed ordering). Use the following seven 4-tuples with bit words, together with their bitwise complements:
    (4,5,6,7) 0011
    (2,3,6,7) 0001
    (2,3,4,5) 0110
    (1,3,5,7) 0111
    (1,3,4,6) 0011
    (1,2,5,6) 0100
    (1,2,4,7) 0000
Each pair of point indices occurs twice, with opposite bit parities in those two rows. The complement copies therefore cover each of its four bit assignments exactly once. Pairs of distinct points lie on a unique affine line, so each non-antipodal label pair occurs in exactly one four-label block. Each label occurs in (d-2)/3 such blocks.

For every block create three disjoint C4 components on fresh vertices, one from each label in each cycle; choose the three distinct cyclic orders so each of the three perfect matchings of the four labels is the opposite-pair matching once. Each label uses d-2 vertices and each non-antipodal label pair occurs twice as adjacent and once as opposite. Add the two special vertices per cell and two holes exactly as in bounded_hole_parity.md: pair antipodal special vertices within each layer, attach each hole to its layer, and join the holes. Fill the within-cell cliques. Then L is (d+1)-regular and its covered cross graph has d(d-2)/4 copies of C4 and d copies of P2, with no other components. All cycles have distinct labels, no odd components, no C6, and the path count is exact (the holes are adjacent in L). Since no P4 exists, every C4 would need an original-hole-neighbor mark; d(d-2)/4>2d for d>10, a contradiction. All d in this construction are >=14.

### Positive definite Gram certificate

Keep U,E,I_H,V,B as in bounded_hole_parity.md: Q=(d-1)I+J-L=V-UU^T, V=B+J, B=dI-E-I_H. B is positive definite since each C4 block has adjacency norm 2 and d>2; the special/hole Schur block is unchanged (minimum eigenvalue d-2-d/(d-1)>0). On each cycle with adjacency F_K and opposite involution R_K, the inverse of dI-F_K is
    alpha I+beta F_K+gamma R_K,
    alpha=(d^2-2)/(d(d^2-4)), beta=1/(d^2-4), gamma=2/(d(d^2-4)).
Multiplication proves this using F_K^2=2I+2R_K and F_K R_K=F_K. For sum-zero label x the cycle solutions and special-layer solutions (dI+P)x/(d^2-1), with zero hole coordinates, have total sum zero. Indeed cycle row sums of the inverse are 1/(d-2) and each label occurs d-2 times; each special layer preserves sum-zero. Thus V^-1 Ux=B^-1 Ux. The compression to label space on sum-zero x equals
    (d-2) alpha I + (2 beta+gamma)(J-I-P) + 2(dI+P)/(d^2-1),
because the adjacent label count matrix is 2(J-I-P) and the opposite count matrix is J-I-P. On the antipodal antisymmetric space the eigenvalue is 1-2/(d(d+1)(d+2)); on the antipodal symmetric sum-zero space it is 1-6/((d-2)(d-1)(d+2)). Both are strictly below 1. On the constant vector the previous inverse works verbatim: entries 1/((d-1)(d-2)) on all cycle vertices, zero on specials, -1/(d-1) at holes. Its compression eigenvalue is 1/(d-1). All eigenvalues strictly below one prove Q positive definite (not merely semidefinite). Also Q1=d^2 1.

### All rounded indicator cuts

The previous all-cut compression proof in bounded_hole_parity.md applies without alteration: each cell has size d, each covered vertex has exactly two external neighbors in distinct other cells or holes, every two distinct cells have exactly two cross edges, each hole has exactly one neighbor per cell, and the holes are adjacent. These are precisely its hypotheses for even d>=8. Thus every W103 rounded indicator cut holds. This is an infinite strict separation from positive definiteness, all W103 rounded cuts, the odd-component test, the exact path-count test, and the clean-cycle concentration condition (all cycles are C4, and only 2d vertices in P2). No binary Gram factor or universal forbidden Ramsey orders are claimed; other prior obstructions may still apply.

The new Lean source concerns local transport, forced P4 and arithmetic consequences. Do not claim acceptance without the strict checker receipt. Complete graph-level and design/Gram proofs above are mathematical.

## Verification

Strict checker run 48908364786, job 150417071025, completed successfully on the first attempt. Six public declarations in regular/OppositeTransport.lean accepted; source SHA256 96a59a64e29e90e425c50d564fcbaa8e02ba0f887c2ca7ff14bb5f752b09bf86, blob 598dff68f4795a0ee12e957dd3c01ab7bdfdd657. Command lake env lean -o OppositeTransport.olean OppositeTransport.lean; exact pinned Lean/FormalConjectures/mathlib, allowed axioms only, exit 0. Immutable/current source bytes matched. Receipt archive b79944aa5f17c09875f65a89302c1e2d50d499c6 includes the actual four historical G16 receipts (ten declarations) as well.

Exact audit source d841918998e17d7d25a91d408522f252a7a0d75f, result a47ba9a16988e48b28268076f00e333d3269dabd, both independently matched local Git blobs 1136787f0401b22f496c495005672830cd398f7e and 1d41c7e89bc39b1b8c7fe2cd37807082fdc13623. SHA256 6f95748e8c4abe028576c1793a3779d082c481db44454719b12756aaed45bd6a and 9399022b8db8b5a617fe9fee70005afd5e38608e6df2572c2f163848e31f808d. Two runs were byte-identical. 38 actual small packings, 152 cell-missing checks, four local C4-free binary transport controls, 56314 scalar profiles (only P3 with one double-hole witness or P4 with two distinct single-hole witnesses survived), 4788 exact design pairs, 25 exact rational inverse vectors, 720603 packed and 542250 singleton cut-profile checks, 200 prescribed-cut samples. Actual small packings have d=2 and no clean C4; the 10-vertex local control is C4-free but not a full saturated realization. Explicit prescribed separators at d=14 and 98 have 42 and 2352 C4 versus 28 and 196 marks. General positive-definite and all-cut certificates are mathematical, not finite-sample extrapolation. The subsequent full exclusion theorem strengthens the path capacity to injectivity and excludes the entire even d>=14 saturated two-hole family.
