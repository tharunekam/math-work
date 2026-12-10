# Integer Burgers cuts give large exact-label original grains

2026-12-10 UTC; w57 generation 3; run w57-erdos99-20261205.
Written mathematics, not independently reviewed or Lean-verified.
This resolves the translational-period obstruction of ORIGINAL-ANGULAR-PHASE-LIFT.md after deleting a controlled number of faces. It uses the elementary integerization in DELAUNAY-CHARGE-TRANSPORT.md and the prior written original Delaunay strain budget. It does NOT resolve global positional injectivity or equality of original distances.

## 1. General finite plane-graph cochain correction

Let G be a finite connected embedded straight-line graph with distinct original positions p(v) in R^2. Let Lambda be a rotated unit triangular lattice (untranslated). Choose an orientation of every edge e from v to w. Write d_e=p(w)-p(v), and suppose r_e in Lambda approximates d_e. For the reverse orientation both increments change sign. Assume r has zero signed sum on every triangular face in a specified family; no condition on complementary face periods is needed. Set u_e=r_e-d_e, with coordinates u_e^1,u_e^2 in a unit lattice basis forming an angle pi/3.

For each coordinate j separately consider the planar dual graph with one node for every face, INCLUDING the unbounded face. For each primal oriented edge let L_e,R_e be its left and right faces; use the dual incidence directed from R_e to L_e with signed flow u_e^j (a negative weight is represented by reversing the arc). A primal bridge, if any, has equal left and right face and contributes no divergence; it may be omitted and assigned correction zero. All other arcs are kept distinct, including parallel arcs. For every face, the resulting divergence (net incoming minus outgoing) is exactly the signed boundary sum of u^j. The boundary is oriented with the face on its left, including the clockwise outer face walk. Original displacement periods telescope to zero. The period of r is in Lambda, so the divergence is an integer, and is zero on every specified triangular face.

Apply cost-preserving integerization with unit costs from DELAUNAY-CHARGE-TRANSPORT.md separately to both coordinate flows. Lift the signed integral flows k_e^j to a lattice increment k_e. Each coordinate has the same face divergences as u^j and
    sum_e (|k_e^1|+|k_e^2|) <= sum_e (|u_e^1|+|u_e^2|).
Consequently the cochain r_e-k_e has zero period around every face, not just the specified triangles. The integer-signed bounded face walks generate the plane graph cycle space. Hence there is an exact label map q:V(G)->Lambda (up to translation) with
    q(w)-q(v)=r_e-k_e
for every oriented edge e, obtained by integrating from one base vertex. It is a single-valued label map on the ENTIRE grain, even around holes. No assumption of simple connectivity is used.

In the 60-degree unit basis, |u|^2=x^2+xy+y^2 and |x|+|y|<=2|u|. Indeed four times the squared norm minus (|x|+|y|)^2 is at least 3(x^2+y^2)-6|xy|>=0. Since every nonzero lattice correction has a nonzero integer coordinate,
    # {e:k_e != 0} <= 2 sum_e |r_e-d_e|.             (1)
Thus integer corrections, or deletion of the edges carrying them, cost at most twice the total original rounding error. This is a discrete Burgers-period correction, independent of Delaunay geometry and global optimality.

## 2. Apply to every original direction grain

Use the direction grains of ORIGINAL-ANGULAR-PHASE-LIFT.md with parameter 0<eta<=1/8, and denote the number of first-stage deleted faces by N_0. On each retained component G, all edge lengths lie in [1,sqrt(1+eta)), and rounding to the common rotated unit triangular lattice has vector error |r_e-d_e|<2 eta. The rounded increments sum to zero on each original triangular face. The graph is the union of these faces, with each edge in at least one face. Apply (1) independently to every grain.

If F_G counts retained triangular faces of a grain and e_G its edges, then e_G<=3F_G. The number of corrected edges in G is <=4 eta e_G. Delete every retained triangle incident to a corrected edge; each edge is incident to at most two selected triangles. Thus
    N_1 <= 8 eta sum_G e_G <= 24 eta sum_G F_G
        <= 48 eta n.
The global label map of the grain restricts to each component after these deletions. Every retained face has unit edge increments and exact face closure in one triangular lattice, so its three DISTINCT labels are an exact elementary lattice equilateral triangle. This is an exact assertion about LABELS of original faces, NOT the physical original side lengths. Every closed walk in the surviving component has exactly zero rounded translation period, including around any holes created by the deletions.

The local affine map from original physical coordinates to q is orientation preserving and uniformly close to the identity on each surviving face. Indeed choose the two edge vectors from one vertex as columns of the 2x2 matrix A. Their lengths are <=sqrt(1+eta), and the determinant magnitude is twice the face area >=sqrt(3)/2. In dimension two the Frobenius norm of the adjugate equals that of A, so the operator norm of A^{-1} is <=sqrt(2(1+eta))/(sqrt(3)/2) <=sqrt(3). The two corresponding label edge vectors differ from them by <2 eta each. Their difference matrix has Frobenius norm <2 sqrt(2) eta, giving
    ||grad q-Id||_op < 2 sqrt(6) eta < 5 eta < 1.
Hence the affine map is orientation preserving on each face, with no reflection or collapse. The face maps agree on common edges. A graph winding around a hole cannot now produce a translation inconsistency, but global distinctness of labels of nonadjacent original vertices is not asserted.

## 3. Cost balance and large exact-label components

The first-stage deletion estimate was
    N_0 <= 2W/eta+B+L+50E/eta,
where W<=1350E/pi+4(B+L) and E,B,L=O(D) for an original global optimizer. Thus
    N_0+N_1 = O(D/eta + eta n).
Since n=Theta(D^2) by the original population bound and half-unit disk packing, choose eta=D^(-1/2) for large D. This gives at most O(D^(3/2)) deleted original faces. The remaining faces decompose into edge-connected components, each admitting a single-valued exact unit triangular lattice label map with ||grad q-Id||_op=O(D^(-1/2)) on its faces.

The sum of exposed boundary edge incidences over the surviving components is at most b_hull+3(N_0+N_1)=O(D^(3/2)). The perimeter-area argument of ORIGINAL-ANGULAR-PHASE-LIFT.md gives that all components of <=S faces together contain O(D^(3/2) sqrt(S)) faces. Taking S=D^(1/2), all but O(D^(7/4)) original faces belong to components with >D^(1/2) faces and the above EXACT, period-free lattice labels. Since each original site is incident to a face and each face has three vertices, all but O(D^(7/4)) original sites are incident to at least one such surviving face.

These are global shape-free components, unlike the previous local disk charts. All counting is on the original triangulation and all cuts are charged to an actual quantitative original strain budget. No new minimizing configuration is constructed.

## 4. Remaining gap and use

The period correction resolves angular and translational holonomy on a nearly exhaustive family of original faces, but permits O(D^(3/2)) cut faces. The diameter-terminal population itself is only O(D) in scale, so it could all lie in the cut region; the robust diameter-grain obstruction is not yet triggered. Furthermore a component can have a long, thin winding geometry, so a small gradient error and exact periods alone do not force globally injective labels or a small absolute phase error. Uniform tiny dilation has zero periods and satisfies every local label statement while still lacking an original unit triangle. The next step is to control original boundary terminals or use these exact-label components to construct an integer-surplus exchange with protected boundary clearances. No unconditional Erdős 99 proof or new native verification is claimed.
