# Exact Gram-filtered near-terminal tagged hypergraph

Scope: normalized binary split charts of the previous split-palette-tags result, with actual real planar squared distances. Let K be the largest realized grade, and let D>0 have grade k=K or K-1, k>0. At a vertex there cannot be two D-neighbors with the same first valuation split: their chord has grade k+2j>K, j>=1. Hence occupied directed tags (a,u) have distinct splits.

For any two tags of distinct splits a,b let P(a,b) be the set of realized physical squared labels W with grade k-|a-b| and normalized odd unit -U_D*u*v modulo 8, satisfying 0<W<=4D. The chord of any actual two neighbors belongs to P: the valuation and residue identities were proved in the earlier split packet, and the triangle inequality gives W<=4D. Define a graph by nonempty P and a 3-uniform compatibility hypergraph by requiring for three tags some U,V,W from their respective three pair sets such that
D*(2UV+2UW+2VW-U^2-V^2-W^2)=UVW.
Indeed, translate the center to zero. Three equal-norm vectors in dimension two have zero Gram determinant; their pairwise inner products are D-U/2, D-V/2 and D-W/2. Expanding four times the determinant gives the displayed identity (up to sign). Every occupied set of tags is a graph clique and every triple belongs to the hypergraph. Let h be the largest size of a simultaneous graph and hypergraph clique. Then 2m(D)<=nh by degree summation, so h<=2 certifies a second rare distance alongside the normalized grade-zero rare label. This is an exact palette obstruction, not just residue compatibility.

A useful quadratic filter follows by completing the square:
(2DW+UV-2D(U+V))^2=UV(U-4D)(V-4D).
Thus for fixed D,U,V at most two W can occur (D>0); use the exact Gram equation to avoid rounding. All arithmetic in the replay is integral, including the cubic Gram test (BigInt). The comparator is the pair-only graph already including the physical chord upper bound; the new hypergraph test is strictly stronger or equal. The sample is the same deterministic 13,289 configurations as the previous tagged-palette replay; conclusions remain conditional on the split chart. No claim of a canonical solution or kernel verification.

The local replay metrics in the accompanying receipt are exact; gramCandidateTriples counts both candidate and observed-star tests, and tagTriangles counts visited/memoized pair-compatible triples, not an exhaustive count over all triples.
