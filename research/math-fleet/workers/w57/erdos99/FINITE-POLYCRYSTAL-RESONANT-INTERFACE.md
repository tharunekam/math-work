# Finite polycrystal comparison: a necessary macroscopic resonant interface

Written mathematics, w57 generation 3, 2026-12-11 UTC. This extends the periodic defect-island comparison in 82e734c69ca573b70d1946ff9144cd5ddba75850. No native Lean or independent review of this geometry is claimed.

## Statement

Fix finitely many unoriented straight-line directions and finitely many full-rank planar period lattices L_i. Consider any sequence of original fixed-cardinality global one-separated diameter minimizers A_k with D_k -> infinity. For each k, at most m straight lines (m fixed), in the fixed directions, partition the plane into sign cells. In each cell choose one of the fixed period lattices and an arbitrary one-separated periodic reference packing with that period lattice (motifs and translations may depend on k and cell). Assign boundary sites to either incident cell. Suppose all but q_k=o(D_k) original sites admit representatives in their assigned reference packing at distance <=eps_k=o(1). The representative need not lie in the original cell. No compatibility across cuts is assumed.

For each cell and each motif coset take the convex hull of its assigned representatives. For a lattice polygon side e write e=g u with g a positive integer and u a primitive vector of the corresponding period lattice. A collinear hull is counted as the doubled segment (two oriented sides); a point or empty set contributes no sides. Call a side resonant if u is parallel to ANY of the fixed cut directions. Let G_k be the sum of g over all resonant sides of all these coset hulls. Then

    liminf G_k / D_k >= 2 gamma = 146/10000,

where gamma=73/10000 is the disk construction constant from Jeong (Dec 3 2026, Theorem 1, eq. (8), https://hexagonmath.org/pdf/2612.00324v1#page=13). In particular if no fixed lattice has a nonzero vector parallel to any fixed cut direction, the proposed approximation is impossible for an unbounded sequence of global optimizers. Moreover some resonant side has length >=c D_k for all sufficiently large k, for a constant c>0 depending only on the finite model. This is a necessary condition on a finite polycrystalline model, not a claim that every optimizer has such a model.

## Proof

Write rho_*=2/sqrt(3), kappa=pi/(2 sqrt(3)), suppress k where harmless, and take eps<=1/4. The fixed lattices have positive fixed covolumes s_i, shortest period lengths >=1 whenever the reference is nonempty (a period is a difference between reference sites), and bounded motif counts M_i<=rho_* s_i by Thue's density theorem. Ignore empty references, which contribute only to the q exceptions. There are at most 2^m sign cells and a uniform finite bound N on the total number of motif cosets across cells. Within a cell, assigned representatives are distinct since 2eps<1. Across cells a reference point may occur twice; we count by cell, not globally, which is an upper bound.

Let K=conv(A), d=D+2eps, and K'=K+B(0,eps). For each sign cell C define the compact convex enlarged cell C' as K' intersect all its sign halfplanes shifted outward by eps (unit normals). Each representative assigned to C belongs to C'. These sets can overlap only within eps of at least one cut line. A strip of width 2eps intersects K' in area at most 2eps*d by Fubini and the diameter bound. Thus, summing multiplicities of area,

    sum_C area(C') <= area(K') + 2(2^m-1)m eps*d
                   <= pi D^2/4 + o(D).                    (1)

The last step uses eps=o(1) and the isodiametric inequality; no assumption about a uniform margin between phases.

For each cell and coset let X be its assigned finite representatives and J=conv(X). For nondegenerate J, Pick's theorem applied in lattice coordinates gives

    |X| <= area(J)/s + 1 + (1/2) sum_e g_e.                (2)

This also holds for collinear J by the doubled-segment convention, since an interval with endpoints in a coset contains exactly g+1 coset points; for singleton or empty X it holds with area and boundary terms zero. The sum of g is <=pi d because primitive length >=1 and the convex perimeter bound also holds for doubled segments. Thus the sum of errors in (2) is O(D). Using J subset C' and summing, with Delta_X=area(C')-area(J)>=0, yields

    n <= q + rho_* sum_C area(C') - sum_X Delta_X/s_X + O(D). (3)

Here empty cosets of a nonempty reference can be included with area zero, and the factor M_C/s_C<=rho_* is used separately in every cell. The disk construction and genuine fixed-cardinality optimality give n>=1+kappa D^2+gamma D for D>400000: take disks of radii increasing to D/2 strictly from below, each of which can contain at most n-1 one-separated sites. Equations (1),(3) imply every Delta_X=O(D), uniformly along the sequence, since there are finitely many possible s_X and every deficit is nonnegative.

We next show that for every fixed T, all sides with primitive length <=T that are NOT resonant have lengths o(D), uniformly over the bounded number of cosets and cells. Suppose not. Extract a subsequence with a side of length >=a D for some a>0. Pass to fixed sign patterns, lattice, motif index, and primitive vector (there are only finitely many vectors of bounded length in the fixed lattices). Translate by any original site and scale by D. All scaled hulls are in a common bounded disk, so extract Hausdorff-convergent subsequences of nonempty compact convex hulls by Blaschke selection. Also pass to limits of normalized cut offsets in the extended real line; cuts escaping to infinity impose either no constraint or an empty cell, and a cell with a long side cannot be the latter. The scaled K tend to a disk of radius 1/2: Oler's inequality, perimeter<=pi D, and n>=kappa D^2+gamma D imply area(K)/D^2 -> pi/4; diameter<=1 after scaling, area is continuous under convex Hausdorff convergence, and equality in the planar isodiametric inequality characterizes disks.

Let C_infty be this disk intersected with the limiting sign halfplanes for the selected cell. All limit points of C'/D belong to C_infty. If C_infty has interior, each compact subset of its interior lies in C'/D eventually: strict finite halfplane inequalities persist, escaping nonempty constraints are eventually vacuous, and interior compacts of a full-dimensional convex Hausdorff limit are eventually inside the approximating convex bodies (by support functions). Thus C'/D converges to C_infty. Since Delta_X/D^2 -> 0, the selected limit J_infty has full area of C_infty and is contained in it. These compact convex sets must coincide: a missing point from a full-dimensional convex body would, by closedness and convexity, exclude a positive-area part. The two limiting endpoints of the selected side are distinct; they form a supporting segment of J_infty (the side direction is fixed and one can pass to a fixed outward normal). A nontrivial straight supporting segment in a disk cut by finitely many halfplanes lies on one of the cut lines: each point of its relative interior is a boundary point, lies off the strictly convex disk boundary except possibly endpoints, and hence lies on some cut line; a finite union of transverse lines cannot cover an interval. This contradicts nonresonance.

If C_infty has empty interior, the distinct limiting endpoints still give a nontrivial segment in C_infty. Its relative interior lies inside the disk. If none of the cut lines contains the segment then some interior point avoids all finitely many lines; all halfplane inequalities are strict there and the cell has interior, contradiction. Hence again the side direction is resonant. This proves the asserted uniform o(D) claim, including collinear hulls.

For fixed T, each convex polygon has at most one side with a given oriented primitive vector (strict exterior turns); this also holds for doubled segments. Hence the sum of g of nonresonant sides of primitive length <=T across all cosets is o(D), by the finite number of fixed vectors and cosets. Sides with |u|>T contribute at most N*pi*d/T. Taking first limsup in k and then T->infinity proves

    sum_nonresonant g = o(D).                              (4)

Now sum (2) again, drop the nonnegative deficits, and use (1),(4):

    n <= kappa D^2 + G_k/2 + o(D).

Comparing with the genuine global lower bound proves liminf G_k/D_k>=2gamma. Each fixed unoriented cut direction corresponds to at most two oriented primitive vectors in any fixed lattice. Therefore the number of resonant sides across all cosets is at most 2bN, where b is the size of the fixed direction family (if b=0, the contradiction is immediate). Some g is >=gamma D/(2bN) for all sufficiently large k, so its side length is at least this large. The proof actually shows any convergent subsequence of such normalized long resonant sides lies on a limiting cut line of its assigned cell.

## Scope and next obligation

This extends the single-phase small-period obstruction to finitely many macroscopic convex sign cells with arbitrary motif translations; even a macroscopic interface is affordable in the count if its orientation is nonresonant. It requires fixed finite period lattices and cut directions (a sequence of changing lattices is not covered without an additional compactness/nonresonance argument). It does not assert that a resonant segment is composed of original unit contacts, or that its endpoints are diameter terminals. The verified original nonunit matching does not imply the finite model. Next: exploit genuine optimality to control resonant interface populations, or derive a finite nonresonant partition directly from original phase transport. External inputs: Pick, Oler, Thue, isodiametric equality, convex compactness, and Jeong's disk construction. No root proof or submission.
