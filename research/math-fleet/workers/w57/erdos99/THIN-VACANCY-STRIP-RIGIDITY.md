# Strip-width obstruction for finite independent vacancies; support-independent nonlinear rigidity

2026-12-13 UTC. Bounded supporting research for w57, run w57-erdos99-20261205; no claim or generation change. Written proof, not Lean-verified. This removes the cardinality cutoff for a specific geometric family, and complements SEVEN-VACANCY-TRIANGLE-PROPAGATION.md and the preceding interval-flex handoff.

## Theorem

Let L be the unit triangular lattice with axial coordinates (i,j), basis e1=(1,0), e2=(1/2,sqrt(3)/2), e3=e2-e1. Let V be any finite independent vacancy set (no pair at distance one). Suppose V lies in a strip of four consecutive lattice rows in any of the three lattice directions. Then:

1. Every finitely supported occupied-site velocity field u satisfying (y-x) dot (u_y-u_x) >= 0 on occupied unit edges is identically zero.
2. For this fixed V there is a positive threshold epsilon(V), independent of displacement-support size, such that every finitely supported one-separation-preserving displacement with sup norm < epsilon(V) vanishes.
3. Thus every finite independent vacancy pattern admitting arbitrarily small compact motions has span at least four in each of the three coordinates i,j,i+j. This width threshold is sharp (the six-vacancy ring). No assertion that epsilon can be chosen uniformly over all finite strip patterns is made.

## 1. Positive stress and the strip proof

On each occupied unit edge xy put w_xy = 1 + the number of vacancies adjacent to both endpoints. Independent vacancies have occupied six-neighbor rings. At any occupied x the sum of its full six unit directions is zero. Deleting a neighbor v removes v-x from that sum, and adding one extra weight on the two incident edges of the neighbor ring adds exactly v-x back, since their directions meet at 120 degrees around x. Hence sum_y w_xy(y-x)=0. The weights belong to [1,3]. Finite support makes all nonzero sums finite. Writing t_xy=(y-x) dot (u_y-u_x) for unordered edges, the equilibrium implies sum w_xy t_xy=0. If every t_xy>=0, each t_xy=0.

Let a=u dot e1, b=u dot e2, c=u dot e3=b-a. Thus a is constant on each occupied horizontal run, b on each e2 run and c on each e3 run. On unbounded runs the constants are zero by finite support.

By symmetry and translation assume V lies in rows j=0,1,2,3. At every occupied site with j<=0 or j>=3, both b and c vanish along outward rays; then a=0 as well. Only rows 1 and 2 can move.

At occupied (i,1) the downward e2 and e3 neighbors are respectively (i,0) and (i+1,0). These are adjacent, so at least one is occupied and at least one of b,c is zero. Consequently motion on row 1 is equivalent to a != 0.

Suppose row 1 has a mobile site, and choose the leftmost one x=(i,1). Its left neighbor h=(i-1,1) must be vacant, else a propagates left. The point (i,0) is adjacent to h and therefore occupied: b(x)=0, so c(x)=-a(x)!=0.

The upward e3 neighbor y=(i-1,2) is adjacent to h and is occupied. Therefore c(y)=c(x)!=0. Its upward e3 neighbor k=(i-2,3) must be vacant (the occupied sites of row 3 are stationary). The upward e2 neighbor (i-1,3) is adjacent to k and thus occupied, giving b(y)=0 and a(y)!=0.

Now z=(i-2,2) is adjacent to h and is occupied, so a(z)=a(y)!=0. Its upward e3 neighbor (i-3,3) is adjacent to k and occupied, so c(z)=0 and b(z)=a(z)!=0. Its downward e2 neighbor (i-2,1) is adjacent to h and occupied. Propagating b down gives a mobile site strictly left of x, a contradiction.

Thus row 1 is stationary. Central inversion about any point of axial j-coordinate 3/2 exchanges rows 1 and 2 and preserves adjacency, so the same argument excludes row 2 motion. This proves part 1 for arbitrary finite independent vacancy sets in the strip, with no enumeration or cluster-size assumption. For strips of fewer than four rows, pad them to four.

## 2. A general coercivity lemma for a fixed vacancy pattern

The following bridges compact infinitesimal rigidity to nonlinear rigidity without imposing a support-radius bound. It applies to ANY finite independent V for which the only compact occupied-edge zero-strain field is zero.

For compact occupied-site u extend at each vacancy by the mean of its six occupied neighbor values; call the extension v. Write Q(v)=sum of |v_y-v_x|^2 over all undirected lattice unit edges and T(v)=sum of ((y-x) dot (v_y-v_x))^2 over the same edges. Write T_occ for the latter restricted to occupied edges. There exists C(V)<infinity with Q(v)<=C(V) T_occ(u).

For completeness the full-lattice discrete Korn inequality Q(v)<=12 T(v) follows directly by Fourier transform on Z^2. For each frequency the three directional difference weights are w_i=|exp(i theta dot d_i)-1|^2, d3=d2-d1 in axial coordinates. The square root of the largest weight is at most the sum of the other two square roots by the complex triangle inequality, also for d1=d2-d3 and d2=d1+d3. If the second largest is W, then the sum is at most 6W. The projection matrices of the two largest directions sum to a matrix of smallest eigenvalue 1/2 (their unit vectors have absolute inner product 1/2). The strain symbol is at least W/2 times the identity, including complex Fourier coefficients. Integration via Plancherel yields the claimed bound, with zero frequencies harmless.

If coercivity failed, take compact fields normalized to Q(v_m)=1 and T_occ(u_m)->0. Subtract the value at a fixed lattice site for pointwise compactness (this does not change any differences). Along a finite unit-edge path the difference is bounded by the square root of path length, by Cauchy-Schwarz and Q=1. A diagonal subsequence therefore converges pointwise to a field v of Dirichlet energy at most 1, by Fatou, with zero occupied longitudinal strains. It still satisfies the averaging rule at the finitely many vacancies.

In each direction, the occupied projection is constant on both infinite tails of every lattice line, and constant on bounded occupied runs. Finite Dirichlet energy forces the positive-tail constants on any adjacent parallel lines to agree: connect infinitely many corresponding tail sites by parallel transverse unit edges; if the constants differed, their projected edge differences alone would have infinite squared sum. The same holds for negative-tail constants. By chaining adjacent lines, each direction has one common positive-tail constant and one common negative-tail constant; a line avoiding V entirely identifies them. At an occupied point on three vacancy-free lines (choose axial (k,k) for large k), the three constants satisfy c=b-a, hence arise from a single translation vector t. Subtract t. All projections are then zero on every unbounded run. Nonzero projections can occur only in the finitely many bounded runs between vacancies; these are finite sets. The occupied limit field modulo translation is therefore compact, so by the assumed compact zero-strain rigidity it vanishes. The averaging rule gives the same constant at vacancies.

All missing-edge strains (there are finitely many) of v_m consequently tend to zero by pointwise convergence of the anchored sequence. The occupied strains already have squared sum tending to zero. Thus T(v_m)->0, contradicting 1=Q(v_m)<=12 T(v_m). This proves coercivity for fixed V. The proof does not claim an explicit or uniform-in-V C.

## 3. Nonlinear conclusion

For an actual compact one-separated displacement with sup norm M, every occupied unit edge has gap 2t_xy+|u_y-u_x|^2>=0. Therefore (t_xy)_-<=|u_y-u_x|^2/2. The positive equilibrium stress gives sum w |t|=2 sum w t_- <= 3 Q_occ, where Q_occ is the occupied squared difference energy. Since |t_xy|<=2M, T_occ<=6M Q_occ<=6M Q(v). Combining with coercivity gives Q(v)<=6 C(V) M Q(v). If M<1/(6 C(V)), Q(v)=0 and compact support implies u=0. This establishes the support-independent threshold epsilon(V) for the strip, as well as for any fixed compact-zero-strain-rigid independent pattern.

Conversely, any nonzero compact zero-strain field yields arbitrarily small actual one-separated motions: on occupied unit edges the squared length becomes 1+s^2 |u_y-u_x|^2, and other lattice distances are at least sqrt(3) before displacement, so sufficiently small s preserves their separation. Thus for a fixed independent finite V the compact-linear criterion is an exact local nonlinear dichotomy.

## 4. Sharp width and original-optimizer consequence

The six vacancies with axial offsets (-2,1),(-1,-1),(-1,2),(1,-2),(1,1),(2,-1) have span exactly four in each of i,j,i+j. Assign velocity Jx (quarter-turn) on the six unit neighbors x of the center, zero elsewhere. Their only occupied unit neighbors are the adjacent mobile ring vertices, the center, and radial exterior vertices 2x. Along every such edge longitudinal strain is zero, so small actual motions follow as above. Hence the span threshold is sharp.

Use the finite missing-component exchange from the worker notes. For an exact lattice phase L and finite missing component C of L minus (A intersect L), suppose the assigned original off-lattice points have injective labels in C; all occupied-label nearest-neighbor edges are one-separated after extending the displacements by zero outside C. If the unassigned vacancies V are independent, are contained in four consecutive rows in some direction, and original label displacement is less than min(1/2,epsilon(V)), the displacement must vanish. The extension is one-separated on nonunit-label pairs as well if the bound is additionally less than (sqrt(3)-1)/2. Consequently a nontrivially displaced coherent component below these thresholds with independent vacancies must have vacancy span at least four in every axial direction. Genuine original optimality independently bounds the total unassigned vacancy count of compatible finite missing components by tau-1, where tau is the original diameter graph minimum vertex cover size (FINITE-MISSING-COMPONENT-EXCHANGE.md).

This is a geometric restriction in addition to the integer vacancy budget: arbitrarily many vacancies lying in a sufficiently thin strip cannot support arbitrarily small compact motions for that fixed pattern. The hypothesis of exact exterior anchors is essential. No uniform threshold over all V, original-optimizer phase coherence, universal exact triangle, or exclusion of the positive-density nonunit matching is proved here. No Lean kernel run or independent review is claimed.
