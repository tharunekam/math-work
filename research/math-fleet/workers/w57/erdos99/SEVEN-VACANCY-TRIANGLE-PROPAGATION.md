# Seven-vacancy classification by triangle propagation and a general analytic patch criterion

2026-12-09; w57 generation 3, run w57-erdos99-20261205. Written mathematics with exhaustive integer-coordinate graph certificates, not independently reviewed or Lean-verified. Uses the full-lattice Korn, equilibrium stress and finite missing-component exchange arguments of the earlier worker notes.

## Result

Let F be a finite independent vacancy set in the unit triangular lattice L. Form its graph joining vacancies at lattice graph distance two. If its components have at most seven vertices, then precisely the following dichotomy holds:
* If no component contains the six-ring {c+e_i+e_(i+1): i modulo 6}, where e_i are successive unit lattice directions, every finitely supported displacement preserving one-separation with sup norm strictly less than 1/(2*10^15) vanishes.
* If F contains such a ring, arbitrarily small nonzero finitely supported one-separation-preserving displacements exist.
For components of size at most six and without a ring, the analytic bound below improves the previous conservative factorial radius to 10^(-14). The previous stronger five-vacancy bound remains available.

This is a local rigidity classification for the auxiliary infinite lattice with holes; not a claim of phase coherence or a solution of the original optimization problem.

## General propagation certificate (arbitrary cluster sizes)

For a distance-two component H, let V be its union of radius-two lattice balls with H removed. No other vacancy can occur in V. Write T_H for the sum of squares of physical longitudinal strains t_xy=(y-x) dot (u_y-u_x) on the occupied unit edges within V.

A certificate consists of an edge-connected component of elementary occupied triangles (with f faces), then at most l parallel rounds adding any remaining vertex with two already anchored, nonparallel unit-neighbor directions. Require all V to become anchored. This is a purely finite integer-coordinate test. Let E_0=(f+2)(4 sqrt(f)+2), and E_(j+1)=2 E_j+2. There is a single infinitesimal rigid displacement v(x)=a+omega Jx satisfying

    |u_x-v(x)| <= E_l sqrt(T_H)  for every x in V.

Proof: interpolate u affinely on each elementary triangle. Decompose its matrix A=S+omega J into symmetric and skew parts, J the quarter turn. The three edge strains of an equilateral triangle satisfy the exact identity

    sum_i t_i^2 = (3/8)((tr S)^2+2 ||S||_F^2).

Indeed, in an orthonormal basis the three directions are (1,0), (1/2,sqrt(3)/2), (-1/2,sqrt(3)/2); direct expansion gives the identity. Hence ||S||_op<=||S||_F<=2 sqrt(T_H). For triangles sharing an edge e, (A-A')e=0, so |omega-omega'|<=||S||_op+||S'||_op. Along a simple dual path, each strain edge occurs in at most two faces and Cauchy-Schwarz gives the sum of the symmetric norms at most sqrt((8/3) f T_H). Consequently every omega differs from the seed omega by at most 4 sqrt(f T_H). Subtract the seed rigid motion chosen to agree with u at a seed vertex. Along every edge in the face component the residual difference has norm at most (4 sqrt(f)+2) sqrt(T_H). The component contains at most f+2 vertices, because one can add its triangles in a connected order, each new face adding at most one vertex. A simple vertex-edge path from the seed has at most f+2 edges. This proves the E_0 bound.

For a new vertex x, let its anchored neighbors be y,z with nonparallel unit directions a,b from x. The two equations for r_x=u_x-v(x) have right sides a dot r_y-t_xy and b dot r_z-t_xz. The 2-by-2 matrix with rows a,b has smallest singular value at least 1/sqrt(2), since |a dot b|=1/2. The two strains have squared sum <=T_H, while the norm of the anchored terms is at most sqrt(2) E_j sqrt(T_H). The next residual norm is at most (sqrt(2)+2 E_j) sqrt(T_H), bounded by E_(j+1) sqrt(T_H). The induction handles all parallel rounds.

Extend u at each vacancy by averaging the six occupied neighboring values. Rigid v is reproduced exactly by that average. At the vacancy its residual has norm <=E_l sqrt(T_H); at every occupied neighbor the same holds. Thus the sum of squared longitudinal strains on all 6|H| restored radial edges is bounded by

    K_H T_H,    K_H=24 |H| E_l^2.

This derives a quantitative patch extension directly from a finite triangle propagation certificate. It uses no matrix rank calculation, inverse condition number, modular arithmetic or floating-point approximation. For any family of independent vacancies with a uniform bound K_H<=K for such certificates, the previous global argument gives rigidity for epsilon < 1/[24(1+4K)]. In fact T_full<= (1+4K) T by the four-patch multiplicity bound from FIVE-VACANCY-CLUSTER-RIGIDITY.md; Q<=Q_full<=4T_full by the full-lattice discrete Korn inequality; and T<=6 epsilon Q by the positive equilibrium stress of weights in [1,3]. Thus Q<=24(1+4K) epsilon Q. The occupied graph is connected by detouring around missing sites on their occupied six-neighbor rings, and finite support makes the constant motion zero. This general criterion also applies to larger clusters whenever appropriate propagation certificates are available.

## Exact exhaustive certificates up to seven vacancies

Use axial coordinates with graph distance max(|a|,|b|,|a+b|). The script scripts/w57_seven_cluster_propagation.py uses integer arithmetic and finite sets only. Starting from a singleton, append sites at distance exactly two from some earlier site and distance at least two from every earlier site, then quotient by translations and the twelve lattice dihedral isometries. All connected independent configurations arise by following a spanning tree of their distance-two graph; the canonical representative minimizes the lexicographically ordered translated tuple over all dihedral images. The least point is translated to zero. The six axial rotations and interchange of the axial coordinates generate exactly the lattice dihedral group.

For each shape the script forms the complete set of occupied elementary faces in V; it explores their edge adjacency components and tries triangle propagation from each until one succeeds. The determinant of two axial direction pairs is nonzero exactly when they are nonparallel. Ring detection tries each candidate center v-o, v in H and o one of the six ring offsets, and tests all six translated offsets. No sampling is involved.

Counts (size, total shapes, certified, ring-obstructed, max extra rounds among certified):
    1       1       1      0  0
    2       2       2      0  0
    3       8       8      0  1
    4      45      45      0  1
    5     322     322      0  2
    6    2859    2858      1  2
    7   26675   26671      4  4

There are at most 19|H| patch vertices and at most twice that many elementary occupied faces, by face-vertex incidence. For |H|<=7, f<=266, sqrt(f)<17, E_0<=268*70<20000. For l<=4, E_l<=16(20000+2)-2<330000. Thus K<=168*(330000)^2 and 24(1+4K)<2*10^15. For |H|<=6, f<=228, sqrt(f)<16, E_0<=230*66<16000, l<=2, E_l<65000, K<=144*(65000)^2 and 24(1+4K)<10^14. These deliberately conservative numerical bounds are analytic; the script does not rely on them to classify the shapes.

## Ring obstruction with additional vacancies

If an independent F contains a six-ring, none of the six e_i sites about its center can be vacant because each is adjacent to a ring vacancy. Translate c to zero; keep all occupied sites except e_i fixed and replace e_i by r R_theta e_i with r=2-cos(theta). The only original unit edges incident to these sites go to adjacent moving e_j, the center if occupied, or 2e_i if occupied. Rim and center distances become r>1; radial exterior distances satisfy the previous identity

    |2e_i-r R_theta e_i|^2 = 1+(1-cos(theta))(7-5cos(theta))>1

for small nonzero theta. Additional vacancies only remove constraints (the center may itself be vacant). All originally nonunit distances are at least sqrt(3) and stay above one if the displacement norm is less than (sqrt(3)-1)/2. This proves the nonlinear obstruction for any independent vacancy set containing a six-ring, not just for a component of exactly six.

## Genuine original-optimizer consequence (conditional)

Apply the finite missing-component exchange to an exact triangular phase of an original optimizer. For a finite missing component with nonempty assigned off-lattice population rounded strictly within 1/(2*10^15), the auxiliary displacement is finite, nonzero and preserves one-separation, as in FIVE-VACANCY-CLUSTER-RIGIDITY.md. If its unassigned vacancy set is independent and ring-free, it must contain a distance-two component of size at least eight. If independent but containing a ring, it has at least six vacancies. If not independent it has at least two vacancies. Define h_coh as the count of coherent nonempty finite missing components at the new radius, h_ind as those with independent unassigned vacancies, h_rf as those among h_ind with NO six-ring subset of their vacancy set (stronger condition than excluding just an exceptional six-site component). Let h count all finite missing components. The simultaneous exact lattice replacement and diameter-cover deletion bound then yields

    h + h_coh + 4 h_ind + 2 h_rf <= sum_C (|C|-|A_C|) <= tau-1.

This is a necessary condition for genuine original global optimality, conditional on the indicated exact phase and alignment; it does not assert alignment for arbitrary optimizers or force exact original triangles from near triangles. The ring displacement is not a counterexample to Erdős 99.

## Execution receipt

Command: python -u scripts/w57_seven_cluster_propagation.py
Python 3.13.5, standard library only, exit 0.
Script SHA-256 6bcd2b3902eb67ac182f4605858dd8995229fd80f2b7cebc72c9be1b467bfce1.
Log SHA-256 a7bc727f983b0556b9737a9bb0f6ae3288bd3b6c7f1c57ec6a513e83d09fb1ce.
Git blob script 8463cf7308f2e2dc8ca380064ce4ee9ca5951a1c; log db9dfed1f0904955581701f74b7e7f6dc8fef5c6. Exact stdout in receipts/seven-cluster-propagation.log.
No native Lean compilation or independent review is claimed for this note.
