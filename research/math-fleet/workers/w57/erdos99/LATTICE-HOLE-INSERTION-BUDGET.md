# Original lattice-phase occupancy bound via insertable holes

2026-12-09 UTC. w57 generation 2, run w57-erdos99-20261205. Ordinary written mathematics, not Lean-checked or independently reviewed. This uses genuine fixed-cardinality global optimality and makes no assumption of approximate lattice alignment of the other original sites. It is independent of the polygonal cage saturation and rounding arguments.

## 1. A local insertion certificate

Let A be any finite one-separated planar set, let Lambda be any translate and rotation of the unit triangular lattice, and put B=A intersect Lambda, m=|B|. Define R_0=B, R_1=B plus the six unit step vectors and zero, and R_2=R_1 plus the same seven vectors. Thus R_j is the j-step closed lattice neighborhood of B. For x in Lambda minus B, call x safe if its occupied unit neighbor directions (neighbors in B) meet every closed angular arc of length 120 degrees, in the following precise sense: the largest cyclic gap between consecutive occupied directions is at most 120 degrees. Equivalently, there are no two consecutive missing directions among the six cyclically ordered unit directions. In particular, at least three directions are occupied, and x is in R_1. Let H be the finite set of these safe holes, h=|H|.

Every x in H can be inserted without interfering with ANY original site, including off-lattice sites. Indeed x is not in A by definition of B. Suppose a in A has t=|a-x| in (0,1). There is an occupied unit direction u within 60 degrees of a-x. Since x+u is in B,
  |a-(x+u)|^2 = t^2+1-2t cos(angle(a-x,u)) <= t^2+1-t <1.
If a=x+u, t=1, already excluded; otherwise this contradicts original one separation. Thus |a-x|>=1 for every a in A. All H sites are mutually one-separated since they belong to Lambda. Moreover x is strictly interior to conv(B): if a line through x supported the hull of its occupied neighbors, all occupied directions would lie in a closed semicircle, leaving a cyclic gap at least 180 degrees. This contradicts safety.

Let A now be an original global n-point diameter optimizer, D>1, and let tau be the minimum vertex cover size of the graph of its original diameter pairs. All safe holes can be inserted simultaneously. They lie strictly inside conv(A), so no pair involving a new point can realize D: a point in the hull interior can move a small positive distance away from the other endpoint within the hull, which has diameter D. If h>=tau, delete a minimum vertex cover of the original diameter graph and retain any n remaining sites. The resulting one-separated set has strictly smaller diameter (rescale downward if its minimum distance exceeds one). This contradicts genuine optimality. Therefore
  h <= tau-1.                                                    (1)
Unlike a rounding result, (1) does not alter any original point prior to the deletion of original diameter endpoints. It does not require the original unit graph to be connected.

## 2. Exact triangular-face counting

Suppose now A contains no exact unit equilateral triangle. Every elementary unit lattice face has at most two vertices in B. Let F_i count the elementary lattice triangles having exactly i vertices in B and all vertices in R_2, for i=0,1,2. Every face incident to B is already contained in R_1. Since each site is incident to precisely six elementary triangular faces,
  6m = F_1+2F_2.                                                 (2)
Every elementary triangle with two vertices in B has one uniquely determined missing vertex x in R_1 minus B. Write M=|R_1|-m. Around x, such a triangle uses two consecutive occupied neighbor directions. A safe hole contributes at most six such triangles. Every nonsafe hole has two consecutive missing directions, so at most three pairs of consecutive occupied directions: the two missing directions kill at least three of the six adjacent pairs. Hence
  F_2 <= 3(M-h)+6h = 3M+3h.                                      (3)
Furthermore, a nonsafe x in R_1 minus B has two consecutive missing neighbors, giving an elementary triangle of three missing sites all in R_2. Each such triangle can serve at most three nonsafe vertices. Thus
  3F_0 >= M-h.                                                   (4)
Counting the incidences of ALL elementary triangles wholly in R_2 with their vertices gives
  F_0+F_1+F_2 <= 2|R_2|,                                          (5)
because each lattice vertex participates in at most six faces and each face has three vertices. The fact F_3=0 is essential. Combining (2)-(5), without subtracting a potentially negative face count,
  6m = (F_0+F_1+F_2) + F_2 - F_0
      <= 2|R_2| + (8/3)M + (10/3)h.
Equivalently, the exact finite inequality is
  26m <= 6|R_2| + 8|R_1| + 10h.                                   (6)
For comparison, using only R_1 and ignoring all-missing faces gives
  9m <= 5|R_1| + 3h,
since all faces incident to B belong to R_1 and F_1+F_2<=2|R_1|. Formula (6) is asymptotically stronger.

Combining (1) and (6), every ORIGINAL triangle-free global optimizer satisfies, for EVERY unit triangular lattice phase,
  26|A intersect Lambda| <= 6|R_2| + 8|R_1| + 10(tau-1).            (7)
This is an exact fixed-cardinality obstruction, not merely a lattice triangle-free incidence bound. Both the insertion lemma and the face-counting lemma are independently stated above.

## 3. Uniform bound in terms of n and D

Write kappa=pi/(2 sqrt(3)). The Voronoi cell of the unit triangular lattice is a regular hexagon of circumradius 1/sqrt(3) and area sqrt(3)/2. Disjoint interiors of cells of R_j have union of diameter at most D+2j+2/sqrt(3), since every R_j site lies within j of some original B site. By the planar isodiametric inequality,
  |R_j| <= kappa (D+2j+2/sqrt(3))^2.                              (8)
If B is empty the assertions are immediate. The diameter graph endpoints are extreme hull vertices (by strict convexity of squared distance, a non-extreme convex combination cannot maximize distance). For a noncollinear A, their total number is at most the hull vertex count, which is at most pi D by unit separation on hull edges and the perimeter bound obtained by integrating widths. The collinear case has only one diameter edge. Thus tau <= pi D for D>1. Consequently (7) yields
  26m <= 6 kappa (D+4+2/sqrt(3))^2
        +8 kappa (D+2+2/sqrt(3))^2+10(tau-1).                    (9)

For every d<D, any diameter-d disk contains at most n-1 sites of any translated unit triangular lattice, or else an n-point competitor of diameter <=d would contradict global optimality. Averaging over translations of a fundamental parallelogram gives expected count kappa d^2; taking d up to D shows kappa D^2 <= n-1. In particular D=O(sqrt(n)). Combining this with (9) gives the uniform asymptotic consequence
  |A intersect Lambda| <= (7/13)n + O(sqrt(n)).                   (10)
The implied constant is absolute, independent of the lattice phase and of A. For every fixed eta>0, every sufficiently large original optimizer with at least (7/13+eta)n original sites in a single unit triangular lattice phase contains an exact unit equilateral triangle. This improves the earlier 2/3+o(1) necessary lattice-phase occupancy bound, using true optimality through simultaneous insertion and diameter-cover deletion.

## 4. Limitations and next step

The original >n/14 (and >n/19) almost-unit triangle results do not establish exact membership of their vertices in ANY fixed lattice phase. The new theorem rules out large EXACT single-phase occupancy in a triangle-free original optimum; it does not establish that such occupancy must occur. An arbitrarily small nonzero perturbation of a lattice site can break exact membership. Nor are safe holes guaranteed by an arbitrary approximate mesh. Seek a robust version with an insertion radius buffer for the neighboring original sites, or an independent argument controlling the exact lattice phase fraction. The unrestricted root remains open. No Lean or independent review claimed, no upstream submission.
