# Sharper isolated-vacancy rigidity: spectral certificate and overlapping patches

2026-12-09 UTC. w57, same run, generation 3. Written mathematics; exact rational finite certificate independently recomputed locally by the author; not a Lean replay or independent mathematical review.

## Statement

In UNIFORM-ISOLATED-VACANCY-RIGIDITY.md replace the vacancy separation >=5 by >=3. Let F be finite, and let u on the unit triangular lattice minus F have finite support, with its perturbed points one-separated. If the mutual graph distance of vacancies is at least s, the following sufficient thresholds force u=0:

* s=3: sup |u| < 1/136;
* s=4: sup |u| < 1/96;
* s>=5: sup |u| < 1/56.

Thus the previous 1/144 radius works even when two vacancies are only three graph steps apart.

## Proof

Retain the earlier positive equilibrium stress and full-lattice discrete Korn inequality. They do not need vacancy separation five: separation three suffices for the six-neighbor rings to have disjoint vertex sets, for the two incident extra ring edges to balance the lost radial direction at every neighbor, and for all radius-two patch vertices (excluding the central vacancy) to be present. Write Q=sum occupied squared displacement differences and T=sum occupied squared longitudinal strains. As before T<=4 epsilon Q, where epsilon=sup |u|. Extend by averaging the six neighbors at every vacancy. Full-lattice Q_full<=4 T_full; Q<=Q_full.

Improve the extension inequality by using the operator norm, rather than the squared Frobenius norm, of the six-by-36 rational certificate B from the earlier proof. The first row is the previous integer coefficient list divided by 144; the others are its 60-degree rotations acting by permuting unoriented patch edges. Longitudinal strain is independent of orientation, so no signs are introduced. In axial coordinates the rotation is (i,j)->(-j,i+j). Exact multiplication gives the first row of the symmetric circulant Gram matrix B B^T:

    (133/108, -199/432, -53/432, 37/54, -53/432, -199/432).

The eigenvalues, by the six Fourier characters, are 3/4, 5/24, 5/2, 11/9, 5/2, 5/24. Consequently each vacancy's six radial strains have sum of squares <=(5/2) times its patch strain sum. This is valid for every actual displacement field, because all six linear identities B M=N hold exactly. See certificate script. No spectral approximation is used.

Patches may overlap when s=3 or 4, but each occupied edge is counted at most m_s times, where m_3=3, m_4=2, m_5=1. Translation and rotation reduce the edge to (0,0)--(1,0). A patch center lies in the intersection of the radius-two balls minus the two endpoints. With axial graph norm max(|i|,|j|,|i+j|), the entire list is

    (-1,0),(-1,1),(-1,2),(0,-1),(0,1),(0,2),
    (1,-2),(1,-1),(1,1),(2,-2),(2,-1),(2,0).

Enumerate all 4096 subsets and discard those having a pair at graph distance <s. The exact finite verification gives 46 feasible subsets and maximum size 3 for s=3; 17 and maximum size 2 for s=4; 13 and maximum size 1 for s=5. In particular these bounds need no assumption about the total number of vacancies.

There are no vacancy-vacancy edges, so every new full-lattice edge is one of the radial edges. Summing the improved patch estimate gives T_full <= (1+(5/2)m_s) T. Hence

    Q <= 4(1+(5/2)m_s) T <= 16(1+(5/2)m_s) epsilon Q.

The strict thresholds above imply Q=0. Detouring any finite lattice path through the complete six-neighbor rings shows the occupied graph is connected, and finite support then forces u=0.

## Original optimizer consequence

Use the same finite-component assignment and exchange as in FINITE-MISSING-COMPONENT-EXCHANGE.md and UNIFORM-ISOLATED-VACANCY-RIGIDITY.md. If a finite missing component C of an original exact lattice phase has nonempty assigned off-lattice population and all these sites round to the phase within 1/136, the unassigned missing vertices must contain two at graph distance <=2. Indeed, otherwise the finitely perturbed lattice with exactly those vacancies satisfies the improved s=3 theorem. For alignment radius <1/96, one obtains a pair at graph distance <=3; for radius <1/56, a pair at distance <=4. These three conditional statements refer to the original optimizer; the auxiliary lattice modification is only the rigidity test.

In particular the original surplus budget h+h_coh <= tau-1 remains valid with the coherent component radius increased from 1/144 to 1/56. At the old radius, clustering is strengthened from distance <=4 to <=2. No near-phase alignment or sufficient finite component count has been proved from arbitrary near-unit triangles; this does not prove the unrestricted root.

## Reproducibility

Python 3.13.5, standard library Fraction arithmetic. The script checks all 216 scalar coefficient identities (six rows, 18 vertices, two coordinate displacements), the circulant Gram identity, exact eigenvalues, and all 4096 subsets of the edge-center set at each separation. Execution exited zero after correction of an initial missing loop variable in the Gram assertion. This is finite arithmetic evidence only; analytic Korn and geometric exchange remain written proofs.
