# Six-vacancy rigidity classification and exact rotating-core obstruction

2026-12-09; w57 generation 3, run w57-erdos99-20261205. Written conditional mathematics and exhaustive exact integer rank computation, not Lean-verified or independently reviewed. Builds on FIVE-VACANCY-CLUSTER-RIGIDITY.md and its earlier stress, Korn and finite missing-component exchange inputs.

## The classification

Let F be a finite independent set of vacancies in the triangular lattice, with distance-two proximity components of size at most six. Call a six-site component exceptional if, up to a lattice isometry, it is the six points e_i+e_(i+1) about a center, where e_i are successive unit lattice directions. If no component is exceptional, then there is a uniform positive rigidity radius independent of F and the displacement support. An explicit (very conservative) radius is

    epsilon_* = 1 / [24 (1+4 K)],    K=8100 * 450^450.

A finitely supported displacement on L minus F preserving one-separation with sup norm less than epsilon_* must vanish.

The radius-two patch, strain matrices M and N and global summation are as in FIVE-VACANCY-CLUSTER-RIGIDITY.md. In particular M is twice the occupied-edge longitudinal strain; N/6 is twice the restored radial strain at the averaged vacancies. The patch contains at most 6*19 vertices (a radius-two ball has 19 sites), so d=2|V|<=228.

The script scripts/w57_six_cluster_rank.py enumerates six-site distance-two connected independent shapes under translations and the triangular dihedral group, by adding one new site of distance two from an existing site and excluding adjacency. Any such connected shape has a spanning tree and can be grown in this manner. Canonicalization chooses the lexicographically least translate under each dihedral map by subtracting the lexicographically least point. This selects exactly the same representative as minimizing over all translations placing one point at zero. Enumeration reproduces the preceding counts 1,2,8,45,322, and finds 2859 six-site shapes. Modular rank over the prime 1009 is d-3 for 2858; one exception has d=98, rank 94. Modular Gaussian elimination is exact: residues remain between 0 and 1008, the intermediate integer products are less than 1009^2, and int64 arithmetic cannot overflow. A nonzero minor modulo 1009 is a nonzero integer minor. The three independent infinitesimal rigid motions lie in ker M and ker N by reproduction under averaging, so every nonexceptional patch has real rank exactly d-3 and ker M contained in ker N. For sizes at most five use the previous exact certificates.

## Explicit norm bound without floating-point proposals

Put r=d-3<=225. Pick r columns and r rows forming an invertible integer minor C of M. Its determinant has absolute value at least one. All entries of M have absolute value at most two. Each cofactor of C is bounded by (2r)^(r-1), by the determinant expansion (the empty minor has determinant one). Thus the entries of C^(-1) are at most (2r)^(r-1) in modulus. All entries of N/6 are at most two in modulus, because one averaging coefficient is 5/6, all others -1/6, and the doubled axial Gram factors have absolute value at most two. Let B act by selecting the r strain rows, multiplying by C^(-1), then multiplying by the selected r columns of N/6. The selected columns span the range of M, and the kernel containment ensures B M=N/6 on every displacement. Every nonzero entry of B has modulus at most (2r)^r. It has at most 36 rows and at most r nonzero columns. Consequently

    ||B||_2^2 <= ||B||_F^2 <= 36 r (2r)^(2r) <= K.

The earlier patch bound for sizes <=5 is also bounded by K. Every patch edge is counted at most four times as in the five-vacancy theorem: one member of each contributing cluster lies within distance two of its endpoint, and these chosen members are mutually at graph distance >=3. Thus T_full <= (1+4K) T; full-lattice Korn gives Q<=4 T_full. The same [1,3] equilibrium stress and one-separation give T<=6 epsilon Q. Together Q<=24(1+4K) epsilon Q, forcing Q=0, and finite support on the connected occupied graph forces u=0.

This enormous explicit constant is chosen to make the rank-to-norm implication rigorous with no numerical conditioning claim; it is not an optimized displacement bound.

## The exceptional component is a genuine nonlinear obstruction

Translate the center to zero. Remove exactly F={e_i+e_(i+1):i mod 6}. These six sites have no unit adjacency; successive ones are at graph distance two. Keep every other lattice site fixed except the six sites e_i. Their only original unit edges are to the center, their adjacent ring sites, and their radial exterior sites 2e_i. This follows by listing the six unit-neighbor directions: the other two neighbors are the deleted vacancies.

For nonzero sufficiently small real theta, write c=cos(theta), r=2-c and move each e_i to r R_theta e_i, where R_theta is rotation about zero. The center stays fixed. The original center-ring and rim distances become r>1. The outward contact has squared length

    |2e_i - r R_theta e_i|^2 = 4+r^2-4rc
    = 1+(1-c)(7-5c) > 1.

All other original pairs have distance >=sqrt(3) unless they are unchanged unit pairs. As the maximum displacement tends to zero with theta, choosing it below (sqrt(3)-1)/2 preserves every originally nonunit distance strictly above one by the triangle inequality, including pairs of moved sites. Thus the resulting infinite packing is one-separated, differs only at six sites, and the seven-site core (center and six ring sites) has no unit contacts at all, including with the unchanged exterior. In particular it contains near-equilateral triangles with sides r tending to one, but no exact unit triangles in that core. Unchanged lattice elsewhere does contain exact triangles; this is NOT a triangle-free global optimizer or a counterexample to Erdős 99.

The exceptional patch's infinitesimal motion is exactly the ring rotation with center and exterior fixed. In axial coordinates its vector scaled by sqrt(3) is (-a-2b,2a+b) on the six ring sites relative to center, zero elsewhere. The script checks Mv=0 and all 36 entries of Nv nonzero (max modulus 15). Hence no linear map B M=N/6 exists for this averaged extension on the exceptional patch. This motion is independent of the three global rigid motions because it vanishes on distinct exterior vertices. Real rank is at most d-4=94 and the computed modular rank gives the opposite inequality. This proves uniqueness of the deficient six-site patch, not merely modular rank failure. The explicit nonlinear displacement shows the five-site size cutoff cannot be extended uniformly to *all* six-site components, regardless of any alternative Korn proof.

## Conditional original-optimizer exchange

For a finite missing component C of an original optimizer's exact lattice phase, use the same injective rounding and extension argument as FIVE-VACANCY-CLUSTER-RIGIDITY.md. Assume nonempty assigned off-lattice population and alignment strictly below epsilon_*. Its independent unassigned vacancy set F cannot have all distance-two components of size at most six and none exceptional. In particular, if the surplus is exactly six and F independent, then F must be the exceptional six-ring, up to lattice isometry. If independent and no exceptional component, the surplus is at least seven. Define h_nr as the count of coherent nonempty independent-vacancy missing components with no exceptional six-site proximity component; h_ind counts all coherent nonempty independent-vacancy components; h_coh counts all coherent nonempty ones; h counts all finite missing components. At this smaller common alignment radius the genuine global exchange gives

    h + h_coh + 4 h_ind + h_nr <= sum_C (|C|-|A_C|) <= tau-1.

For h_coh not h_ind the prior lower bound two still applies (a single vacancy is independent and rigid); for h_ind the prior bound six applies; for h_nr the new bound seven applies. No proof of phase coherence in arbitrary original optimizers is claimed. The proof does not turn an approximate or alternative-minimizer triangle into an exact original triangle.

## Execution receipt

Command: OPENBLAS_NUM_THREADS=1 python scripts/w57_six_cluster_rank.py
Python 3.13.5, NumPy 2.3.5; exit 0. Exact stdout: receipts/six-cluster-rank.log.
Script SHA-256 371e1974d9f877d0c0fbc645fd3a2e3df296bcb9a7f686a5fed91ea4a7f4e7b6.
Log SHA-256 c74bccfb78af52e47c8d45beb023c004677c191c96503b77da8b2f52e835e414.
Expected Git blobs: script 9b2846635d9c6a6b85d2223cb1543bd5cf58611b; log 977d8b51e7626708de4c061311a4be65ba48819d.
No Lean build or independent mathematical review is claimed.
