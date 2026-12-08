# Exact multiplicity-corner recursion and uniform quadratic gluing bound

This removes the Sidon hypothesis from the previous random-order bound (fbbe7d7902c73cbb7de282e9902b46fd8419c9ca). It handles arbitrary repeated directions and arbitrary repeated sums in the two slices. Uses the previously established exact split recursion (22bedb058672aa97b68d3336f6d24745bdb1f6df). Research only; no external originality or root proof claim.

Let H be any finite binary vector space, B,C nonempty subsets of H, b=|B|, c=|C|, A=B union (t+C), t outside H. For a set X, D_X is the plane-to-direction incidence matrix, W_X its tetrahedron row space, delta_X=dim ker D_X-dim W_X. Put J=((B+B) intersect (C+C)) minus {0}, I=P_B intersect P_C (shared represented planes), d_inter=dim(im D_B intersect im D_C), w_inter=dim(W_B intersect W_C). Define kappa=dim ker D_I-w_inter>=0. Write X_s=B intersect (C+s), m_s=|X_s| for s in B+C, and S=bc-|B+C|.

## Exact arbitrary-multiplicity matrix

The coordinates are B×C, partitioned into sum blocks indexed by s. An occurrence omega=(s,{x,x+a}) of direction a is an unordered edge of the clique on X_s, with binary incidence vector v_omega=e_(x,x+s)+e_(x+a,x+a+s). If a has multiplicities p_a and q_a as unordered pair directions in B and C, it has exactly 2 p_a q_a occurrences across the cliques. In particular every a in J occurs.

For each a choose any one occurrence omega_a as reference. Define R_* to have rows v_omega+v_omega_a for every other occurrence of direction a. Its row space does not depend on the choice of references. There is also a rectangle subspace R_0: for each B pair {x,x+a} and C pair {y,y+a}, take the four-corner row supported on their product. This row is a difference of the two incidence occurrences at s=x+y and s+a, so row(R_0) is contained in row(R_*).

The exact identities are
    rank D_I = |J| - S + rank R_*,
    delta_A = delta_B + delta_C + S-rank R_* - (|J|-d_inter) - kappa.      (1)
If both slices are saturated, kappa=0. If both are Sidon, R_* is exactly the previous rectangle matrix and |J|-d_inter=rank M. No condition on p_a,q_a or density is needed.

Proof. The kernel of R_* consists of potentials on B×C whose difference along every occurrence of direction a has a value g(a) depending only on a, not the occurrence. The induced map ker R_* -> F_2^J has image precisely the annihilator of im D_I. Indeed a shared represented plane has B and C triangle representations with the same three nonzero directions; these triangles can be aligned by a translation, by matching the vertices where two specified pair directions meet. Thus it is a triangle of at least one X_s. Conversely every triangle of X_s gives a shared plane. Accordingly g annihilates D_I exactly when the edge labels g(x+x') have even sum on every triangle of each clique X_s. Such labels are cut differences on the clique, by fixing an anchor and writing the potential as the label on the anchor edge. They can be realized simultaneously on all blocks independently because the sum blocks partition B×C. The kernel of the induced map consists of constants on each block, of dimension |B+C|. Hence
    dim ker D_I^T=bc-rank R_*-|B+C|=S-rank R_*.
This proves the first identity. The prior exact split theorem gives delta_A=delta_B+delta_C-|I|+d_inter+w_inter; inserting kappa and the first identity yields (1). QED.

## Random-order bound, without Sidon assumptions

The earlier clique rank argument uses only the rectangle rows R_0, not uniqueness of directions. Every edge of X_s determines exactly one rectangle with other alignment t=s+a; every rectangle has two distinct sum blocks. For an order of B+C choose independent projected incidence rows in each earlier block; their union is independent by the earliest nonzero block argument. Thus rank R_0 is at least the sum of these local incidence ranks, for every order.

Within a clique X_s of size m, the first two vertices give expected rank 1/2; the first three give expected rank 5/4 because the three pair directions are distinct and the number of their other translations later than s is uniform on 0,1,2,3. For each additional vertex x_i, the i-1 translations s+x_i+x_j for j<i are distinct, so the probability of at least one later translation is 1-1/i. Adding such an edge raises the lower bound on local rank by one. This remains true with repeated pair directions elsewhere: the proof needs only distinct differences from one fixed vertex.

Define L(1)=0,L(2)=1/2,L(m)=3/4+sum_{i=4}^m 1/i for m>=3. By the same expectation argument,
    0 <= S-rank R_* <= S-rank R_0 <= sum_s L(m_s).             (2)
The inequalities L(m)<=m/4 and L(m)<=6m/25 for m>=5 follow from the values at m=2,3,4,5 and the decreasing increments. Therefore, with n_1=#singleton overlaps and T_large=sum_{m_s>=5}m_s,
    delta_A-delta_B-delta_C
       <= bc/4 - n_1/4 - T_large/100 - (|J|-d_inter) - kappa.   (3)
In particular delta_A <= delta_B+delta_C+bc/4. This is an unconditional uniform gluing bound even in the heavy repeated-direction regime. Since |J|-d_inter >= dim span J by the earlier direction-sum kernel observation, that dimension can be subtracted as an explicit correction when d_inter is unknown.

## Global consequence

For every nonempty n-point binary affine restriction X,
    delta_X <= n(n-1)/8.                                     (4)
Proof by induction: a singleton has zero defect; for n>=2 choose a binary affine hyperplane split with both slices nonempty (some linear functional distinguishes two points). Apply (3) and the two induction bounds:
    delta_X <= b(b-1)/8 + c(c-1)/8 + bc/4 = n(n-1)/8.
This is independent of ambient dimension, repeated sums, or saturation. Equivalently the total noncoboundary compatibility dimension has a quadratic universal bound. This does not improve the earlier sharp random-template leading threshold automatically, and the optimal global coefficient is not settled.

## Mathematical significance and limitations

The 1/4 gluing coefficient is asymptotically sharp over arbitrary two-slice configurations even after subtracting the endpoint-rank term, by the existing scalar Gold shear family. Thus repeated directions do not permit a larger leading *single-split* increment; their extra reference comparisons can only shrink the available compatibility space. The exact new terms rank R_* - rank R_0, kappa, and |J|-d_inter separate three distinct losses. The next promising question is whether one can exploit compatible nonrandom templates through a multi-scale arrangement rather than a larger local gluing coefficient, or show the reference comparison excess is large whenever many directions are heavy. The unrestricted Ramsey problem remains open.

The exact audit constructs both matrices, independently computes common plane ranks and the entire anchored tetrahedron space for B,C,A, checks the three intersection terms, and verifies (1)-(4) on exhaustive tiny pairs, random non-Sidon pairs, and structured partially filled flats. It checks the random-order block-rank inequality, multiplicity counts, and the stability inequality exactly with rational integer arithmetic. Two deterministic V8 executions agreed and the source and stdout are recorded. The Lean candidates formalize the elementary Boolean comparison identity and numerical recursion only; the full linear-algebra theorem is analytic, not kernel-verified, and no official root checker is claimed.
