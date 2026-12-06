# Three-pin split-prime compatibility and spatial triple budget (research only)

## Statement and spatial counting

Let A,B be disjoint n-point Gaussian integer sets in disks of radii R_A,R_B. Let P_i be disjoint nonempty blocks of split rational primes. A covered edge is a pair whose positive squared distance is divisible by at least one prime from each block (all blocks required, not a single dyadic block). Let E=eta*n², 0<eta<=1 and eta*n>=16. There exist three distinct pins a1,a2,a3 in A with every squared pair separation at most H=288 R_A²/(eta*n), and at least eta³ n/32 common covered neighbors in B.

Proof: take m=ceil(8/eta), k=floor sqrt(n/m) >=1. Partition the bounding square into k² cells (assign boundary points uniquely), then each cell's points into groups of size at most m. The number g of nonempty groups is <=k²+n/m<=2n/m. Each group has squared diameter at most 8R_A²/k²<=32 R_A² m/n<=288 R_A²/(eta*n). For each b and group G write d=number of covered neighbors of b in G. Across gn such cells, sum d=E. Since 2gn<=4n²/m<=E/2, sum (d-2)_+>=E/2. Convexity of x³ yields sum binom(d,3) >= sum (d-2)_+³/6 >= E³/[48(gn)²]. The number of triples inside groups is at most n m²/6. Dividing gives a triple with common covered neighbors at least E³/(8 g² n³ m²)>=eta³ n/32, as gm<=2n. No assumption on occupancy of the full CRT period is made.

## Exact oriented local factors

For split p fix s with s²=-1 mod p. A slot is (p,sign) and the associated linear residue is x+sign*s*y mod p. An edge is covered at p iff at least one of its two slots agrees. For the three pins, in each required block choose one slot per pin. An assignment is compatible iff whenever two selected slots are equal, the corresponding pins agree in that residue. For each compatible assignment let J be the product of the rational primes labeling its DISTINCT slots (both slots of a prime, if used, contribute p²). Chinese remainder and the Gaussian factorization of split primes show that the simultaneous congruences give one Gaussian ideal coset of index J. Distinct assignments may give the same coset; deduplication is valid, or keep duplicates for an upper bound.

For each block write C_i for the number of compatible assignments and T_i for the sum of 1/J. Set C=product C_i and T=product T_i. The global coset union contains the entire three-pin common covered neighborhood. By Gaussian ideal principality its cosets have minimal separation sqrt(J). A disk of radius R_B therefore contains at most (1+2 R_B/sqrt(J))² points of each coset, by disjoint open disks of radius sqrt(J)/2. Sum and use Cauchy-Schwarz followed by 2ab<=a²+b²:

    common neighbors <= C+4R_B sqrt(C T)+4R_B² T <= 2C+8R_B² T.

For the close triple produced above, necessarily eta³ n/32 <= 2C+8R_B² T. This is an actual common-neighbor constraint, NOT an actual distance palette or a sufficient coverage condition. It is not asserted stronger than the previous two-pin estimate in every regime.

The local factor also has a closed form. For a block let S be its oriented slots, w_s=1/p_s, W=sum_s w_s, V=sum_s w_s² and U=sum_s w_s³. Let A_ij be the slots on which pins i,j agree and A_123 the slots on which all three agree. Classify the three selected slots into all distinct, exactly two equal, or all equal. Then

    T_i = W³-3 W V+2 U
          + sum_{i<j} sum_{s in A_ij} w_s (W-w_s)
          + sum_{s in A_123} w_s.

The first term is the ordered distinct-slot sum; the second term counts the unique repeated pair, with a different third slot; the last counts the all-equal assignments. Setting every w_s=1 gives C_i. For primes p>H no two distinct close pins agree in either slot, because agreement implies p divides their positive separation norm <=H. Consequently such blocks with only these primes have T_i equal to the distinct-slot term. In particular a one-prime block entirely above H cannot have any compatible triple, and therefore cannot cover eta*n² edges under the stated hypotheses. This conclusion concerns one required block within a possibly much larger separated-block construction.

## Exact CRT density, separate from physical capacity

For a block and a prime p let v_p(M) count the residue points mod p whose set of covered pins is exactly M subset {1,2,3}. Combining independent prime residues by OR convolution, starting with mass one at the empty set, gives the exact number of full-cover residues modulo the block period at the full mask. Dividing by product p² gives the exact period density. The union-bound density T_i is at least this density. This identity gives no uniform physical mask occupancy at a sparse height; only the coset packing estimate above provides the finite physical upper bound.

## Experiment and review

The source triple-anchor-search.js constructs actual balanced masks in a physical disk of radius ceil(3 sqrt(n)), across three two-block prime choices. It starts with three anchors, alternates coverage-ranked two-color updates and performs two sweeps of exact full-palette descent while retaining at least 90% of initial coverage. The 90% threshold and local candidate search are experimental choices, not optimality guarantees. Every mixed pair is counted.

The separately written triple-audit.js recomputes every full histogram using BigInt expanded norms and coverage from split-coordinate equality. For the selected diagnostic triple in each mask, it independently enumerates compatible assignments, computes exact field-point mask counts and performs OR convolution. It also enumerates ALL unordered triples of the saved A and counts their common covered neighbors in the entire physical disk and in B by exact bitset intersection. The physical disk includes A itself, hence its maxima are upper bounds even before enforcing disjointness. All saved scopes have maximum physical triple common neighborhood smaller than n, excluding complete coverage by any n-point B in this disk with these fixed A. This is not a global obstruction to arbitrary A or B.

Summary: {"scopes":12,"crossPairs":65280,"triples":1165680,"histogramEntries":4076,"localAssignments":1536,"localFieldPoints":242448,"primitive":12,"improved":10,"fullCoverImpossible":12,"minimumBySize":[[16,32],[32,54],[64,85],[128,927]],"maxPhysicalBySize":[[16,2],[32,4],[64,11],[128,37]],"ratioRange":[1330.3899537343025,252756.87873015873]}.

All actual spectra are primitive; no improvement on compact parity-grid reference. The ratio range measures the reduction in the sum of reciprocal coset indices from compatibility filtering, not a reduction in attained palette or total geometric capacity. The new theorem is ordinary mathematics, not kernel verified. The second implementation is same-worker computational review; no independent human reviewer was available. No full root or submission.
