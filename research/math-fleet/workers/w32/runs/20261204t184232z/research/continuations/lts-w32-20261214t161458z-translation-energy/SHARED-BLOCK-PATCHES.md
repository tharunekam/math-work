# Shared-direction two-block patches: exact vector counts and a linear scalar obstruction

Classification RESEARCH_ONLY. This investigates a correlated rectangular multiplier family with genuine complete pair-dependent divisor coverage, not the full independent sign cube.

Let p,q be coprime squarefree products of distinct odd Eisenstein split primes, alpha,beta Eisenstein integers of norms p,q, each having one orientation at each prime. Write alpha_0=alpha, alpha_1=conj(alpha), beta_0=beta, beta_1=conj(beta). For finite nonempty integer index sets I,J and a real integral offset c, form four actual cells
  X_ab={alpha_a beta_b c + alpha_a q i + beta_b p j : i in I, j in J}.
Let A=X_00 union X_11, B=X_01 union X_10. Require every point strict on its designated arm at every selected prime: the other projection is nonzero. The condition at a p-block prime depends only on i, since the j-term is divisible by p, and the condition at a q-block prime depends only on j. This enables independent selection of common eligible I and J for all four cells. It is not an assumption of independently chosen physical orientations.

Each cell has |I||J| distinct points, since the two step directions are nonparallel. Indeed alpha_a/beta_b would be real in Q(omega) only if rational, whose squared norm ratio p/q is not a square. Distinct cells are disjoint by strict orientations. At every mixed edge exactly one block has matching orientations and the other has opposite strict orientations, so the gcd of its attained norm with pq is EXACTLY p or q. Both supports occur equally often in equal-quota cells. This is full actual coverage of all mixed edges, not just a necessary divisor pattern.

The physical radius is at most sqrt(pq)(|c|+sqrt(q) max|i|+sqrt(p) max|j|). It is below the full coordinate CRT period pq whenever the expression in parentheses is <sqrt(pq). Growing-prime asymptotic feasibility of a suitable near-origin rectangle is NOT established by this estimate.

## Exact attained displacement count

For a pair sharing alpha, difference vectors are
  alpha(beta-conj(beta))c + alpha q (i-i') + p (beta j-conj(beta) j').
Assume diam(J)<q. If two such vectors agree, divide by alpha and reduce modulo each oriented prime factor of beta; the only surviving term forces the difference of j' indices to be 0 mod its rational prime. Conjugate reduction forces the difference of j indices to be 0 mod that prime. CRT gives q divisibility, so both index differences vanish by diameter. Then the difference of i-i' vanishes. Thus the exact number of distinct displacement vectors is |I-I||J|^2. For a pair sharing beta it is |J-J||I|^2 provided diam(I)<p. Conjugation exchanges opposite cell pairs with the same actual scalar palettes (real c). The two support palettes are disjoint by the gcd decoder. In particular arithmetic progressions of length t give at most 2(2t-1)t^2 scalar labels across the entire balanced 2t^2+2t^2 configuration; this is an upper bound, not asserted attained.

## Exact scalar lower bound

In the alpha-shared pair, fix one j' in J and let j vary. At each prime r in the q block the two endpoints are strict opposite axes; the i and i' translations vanish in both split coordinates. The nonzero projection of the first endpoint changes affinely with j, with nonzero slope from p beta. The second endpoint's nonzero projection is fixed and nonzero. The norm difference modulo r is the negative product of those projections, so equality forces equality of j modulo r. By CRT the different j residues mod q produce disjoint actual scalar label sets. For any fixed j,j', the norm is a positive-leading-coefficient quadratic polynomial in d=i-i'. Each attained label has at most two such d values. Since |I-I|>=2|I|-1, at least |I| labels occur for each j residue. The symmetric argument for the beta-shared pair gives
  K >= |I| |J mod q| + |J| |I mod p|.
If diam(I)<p and diam(J)<q, this is K>=2|I||J|=n. Thus the shared-direction family cannot solve the root despite perfect divisor coverage and extensive repeated displacement vectors.

The same argument is uniform for unequal independent nonempty rectangular index sets I_a,J_a in each occupied cell. For a pair sharing alpha, use either side's distinct j residues and any fixed opposite j index to get at least
 max(|J_a mod q|,|J_b mod q|) ceil((|I_a|+|I_b|-1)/2)
actual scalar labels. The beta-shared version swaps the roles. If the larger color has size N and its two cells have index diameters below both corresponding periods, pick its larger occupied cell (>=N/2) and any opposite occupied cell. The same lower bound is >=N/4, independent of the smaller color size. Consequently the accuracy-dependent epsilon/H criterion is excluded under these rectangle and diameter hypotheses, not for arbitrary masks.

## Exact evidence

48 full balanced configurations (16 compact multiplier controls, 16 nearest eligible shared-direction rectangles, 16 progression-preferred rectangles), four widely separated prime pools, t=3,5,8,10. All 710496 mixed pairs checked directly; all 48 spectra primitive, all selected primes active and nonuniversal, exactly one full block divides every mixed edge. 47 configurations subperiod (one progression rectangle exceeds period). All 128 shared-direction class pairs satisfy the exact vector-count identities and scalar lower bound in the separate Python replay. Compact controls use the same tags and quotas but are not radius matched. No shared-direction case beats its compact control; 11 progression-preferred cases strictly improve on the nearest eligible rectangle. For example at n=128 with blocks 7,13,19,31 and 109,127,139, compact control K=792, nearest K=2795, progression K=1913. The compact pair uses 4096 distinct vectors and about 396 labels; the progression pair uses 960 vectors and 953 or 960 labels. The much greater number of equal-vector collisions does not translate to greater scalar compression.

Independent Python reconstruction re-enumerates all mixed pairs and compares the projected 48 records (case parameters, radius, gcd, scalar labels and vector counts in each pair) with the JS census. The output FNV-1a fingerprint matches; SHA256 of the Python canonical projection is also recorded. Same-worker review, not an external review. Search bounds, pools and controls were worker-selected, and no global optimality, divergence of weighted mass, or root certificate is claimed.
