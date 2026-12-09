# Uniform rigidity for independent vacancy components of size at most five

2026-12-09, w57 generation 3, run w57-erdos99-20261205. Written conditional mathematics with exact integer certificate checks; not Lean-verified or independently reviewed. Extends TWO-VACANCY-CLUSTER-RIGIDITY.md, and removes the distance-four separation requirement at the cost of a smaller displacement radius.

## Theorem

Let F be a finite set of nonadjacent vacancies of the unit triangular lattice L. Join two vacancies if their lattice graph distance is exactly two. Suppose each connected component has at most five vacancies. Let u be a finitely supported displacement on L minus F, with the moved sites one-separated. If epsilon = sup |u_x| < 1/7512 then u vanishes identically. The radius is uniform in the number of vacancies and support size.

## Local certificates

For one distance-two component H, define its patch V as the union of the graph-radius-two balls about H, minus H. Every vertex in V is occupied: a different vacancy there would be at distance at most two from a member of H. Patches of different components may overlap.

There are 1, 2, 8, 45, 322 shapes for |H|=1,2,3,4,5 respectively, up to translation and triangular-lattice dihedral isometries. The accompanying script exhaustively enumerates them by adding a site at distance exactly two from an existing one, excluding sites adjacent to existing vacancies. Completeness follows by growing a connected distance-two graph along a spanning tree; canonicalization by translations, the six axial rotations and reflection preserves the hypotheses. The axial graph metric is max(|a|,|b|,|a+b|).

Use axial displacement coordinates (basis unit vectors meeting at 60 degrees). M is the integer matrix of twice the physical longitudinal strain on each occupied unit patch edge. N is the integer matrix of twelve times the physical radial strain on the six edges at each vacancy when its displacement is set to the average of its six occupied neighbors. The factor twelve clears both the axial Gram denominator two and average denominator six.

The script chooses r=d-3 columns of M, where d=2|V|, forming C; N0 selects the same columns. Modular elimination chooses the columns, but the actual real rank is independently certified by the left-inverse residual inequality below. The two translations and infinitesimal rotation are three independent vectors in ker M and ker N (neighbor averaging reproduces the vacancy position for every infinitesimal rigid motion). Thus rank M is at most d-3. C has full column rank, so ker M consists of exactly those rigid motions and is contained in ker N.

Set S=2^20. NumPy floating-point pseudoinversion only proposes integer matrices Li and Bi. Every decisive check after the proposal uses exact Python integer object arithmetic. Put L0=Li/S, D=Bi/S, E=I-L0 C, R=N0/6-D C. The script certifies

    4 ||S I-Li C||_F^2 < S^2,
    400 ||S N0-6 Bi C||_F^2 ||Li||_F^2 <= 36 S^4,
    max absolute row sum of Bi Bi^T <= 76 S^2.

The first implies ||E||_2<1/2, hence K=(I-E)^(-1)L0 is a left inverse of C and ||K||_2<=2||L0||_F. The second implies ||R||_F (2||L0||_F)<=1/10. Define the exact real matrix B=D+R K. Then B C=N0/6. Since ker M is contained in ker N and the columns of C span the range of M, B M=N/6 on all displacement vectors. The third gives ||D||_2^2<=76 by the symmetric Gram row-sum bound. Thus

    ||B||_2 <= sqrt(76)+1/10 < sqrt(78).

Both M and N/6 measure twice physical strain, so on each patch the sum of squared radial strains after averaging is at most 78 times the sum of squared original occupied patch strains. This is an exact inequality certified without relying on the accuracy of the floating-point pseudoinverse. The script checks all 378 shapes. Maximum Gram ceilings by size are 4,13,25,56,76.

## Global overlap, stress and Korn

At any occupied edge xy, every cluster whose patch contains the edge has some member within two lattice steps of x. Choose one such member from each cluster. Members of distinct components are at distance at least three. The script exhaustively checks that a punctured radius-two ball has at most four sites mutually at distance at least three. Therefore each occupied edge is counted at most four times in the sum of patch energies.

Let T=sum t_e^2 and Q=sum |u_y-u_x|^2 over occupied edges, where t_e=(y-x) dot (u_y-u_x). Extend u to vacancies by averaging the six occupied neighbors. There are no vacancy-vacancy edges. The local estimates and overlap bound give T_full <= (1+4*78) T = 313 T. The previously proved full-lattice discrete Korn inequality gives Q <= Q_full <= 4 T_full. All sums have finite support.

As in TWO-VACANCY-CLUSTER-RIGIDITY.md, assign each occupied edge weight one plus the number of vacant six-neighbor rings containing it. Because vacancies are nonadjacent, all ring vertices exist, each edge belongs to at most two rings, and weights lie in [1,3]. At every occupied vertex, the two extra ring directions replace each absent unit-neighbor vector exactly, hence this is an equilibrium stress. Noncontraction gives 2t_e+|u_y-u_x|^2>=0. Equilibrium gives sum w_e t_e=0, so sum w_e |t_e|<=sum w_e |u_y-u_x|^2. Using |t_e|<=2 epsilon yields T<=6 epsilon Q. Therefore

    Q <= 4*313*6 epsilon Q = 7512 epsilon Q.

Strict epsilon<1/7512 forces Q=0. The occupied graph is connected because a path through any missing vertex can detour along its complete occupied six-neighbor ring. Finite support gives u=0.

## Consequence for the ORIGINAL optimizer

Use FINITE-MISSING-COMPONENT-EXCHANGE.md. In a finite missing component C of an exact triangular phase, suppose the nonempty assigned off-lattice original population A_C rounds within strictly 1/7512 of that phase. Rounding is injective and belongs to C by one-separation and blocker locality. The auxiliary lattice with these sites moved to A_C and the unassigned vacancies F removed is one-separated, with finite nonzero displacement. The theorem implies either F contains adjacent vacancies or its distance-two proximity graph has a component of size at least six.

Thus every coherent nonempty component has surplus at least two and every such component with independent vacancies has surplus at least six. If h counts all finite missing components, h_coh counts coherent nonempty ones at the new radius, and h_ind counts those among h_coh with independent F, the original optimizer satisfies

    h + h_coh + 4 h_ind <= sum_C (|C|-|A_C|) <= tau-1.

Here tau is its minimum diameter-graph vertex-cover number. The last inequality uses genuine fixed-cardinality diameter shortening via simultaneous replacement, not merely local packing or a new optimizer of equal diameter. This bound strengthens the independent-component surplus at the smaller radius. It does not establish the necessary phase coherence for arbitrary original optimizers, and it does not prove the unrestricted Erdős 99 statement.

## Reproducibility

Run OPENBLAS_NUM_THREADS=1 python scripts/w57_five_cluster_certificate.py with Python 3.13.5 and NumPy 2.3.5. All 378 shape assertions, exact residual and Gram inequalities and the center multiplicity check passed. The stdout is in receipts/five-cluster-certificate.log. The earlier exploratory guess that the punctured ball has six or seven independent sites is not used; the actual needed distance-three multiplicity is four. No Lean execution or independent mathematical review is claimed.
