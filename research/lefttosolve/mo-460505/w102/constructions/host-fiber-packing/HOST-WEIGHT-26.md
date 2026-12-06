# Symmetry-independent host-weight bound via affine-fiber packing

Reconciles and publishes the previously local W102 replay. Assumptions now checked directly against ../EXTENSION-112.md, ../CAP-SECTIONS.md and ../PROJECTIVE-TRIANGLE.md at observed W102 head 870e12963241e1ae28e7b579e448a9d86b7083ed. This concerns only the conditional regular ternary translation model (2187,3,27); no signed construction reservation changes.

There are 109 distinct three-dimensional vector hosts in F3^7. Each projective point P is covered by 1+3w(P) hosts with w(P) a nonnegative integer supported on the 112-point short cap. The sum of all weights is 108, by counting 109*13=1093+3*108. Every host contains exactly four shorts (nine nonshorts) and different hosts intersect in at most one projective point.

**Theorem.** For a host H put W=sum_{P in PG(H)} w(P). Then W<=26. If H contains at most three, two or one positive-weight directions, the respective bounds are 25,21,12.

Fix H. Exactly 3W other hosts meet H in a projective point, and D=108-3W other hosts are disjoint from H in projective space. The quotient V/H has dimension four and 40 projective points. Over each such point q the projective lifts form an affine three-space of 27 points (choose a nonzero representative of q). Every host meeting H projects onto a two-dimensional vector space and contributes one affine line of three points in each of four fibers. Each such line's direction is the short intersection point with H and has positive weight. Every disjoint host contributes one singleton in each of thirteen fibers. No two selected affine lines in a fiber can be identical, since two hosts cannot share two projective points.

In a fiber write r for the number of selected lines, c(p) for their multiplicity, E=sum_p max(c(p)-1,0), O={p:c(p)>=2}, o=|O|. Every overlap point belongs to the positive-weight support, so O is a cap. No line parallel to any used direction contains two points of O: these two together with the short direction at infinity would violate the projective cap. The number of holes (points on no selected line) is 27-3r+E.

## Exact local inequalities

In every such fiber,

    3r+2E-o <= 29.

If at most three directions are used the right side can be reduced to 27. If at most two directions are used then E=o; for one direction E=0. For a disjoint line family these inequalities follow directly since 3r<=27. In an overlapping family translate an intersection of two chosen lines to 0 and normalize their directions to e1,e2. Any ordered list of two or three cap directions is independent and can be extended to a projective quadrangle, and any four cap directions can be normalized to e1,e2,e3,(1,1,1). The last assertion follows by choosing the first three as basis and rescaling them to make all coefficients of the fourth equal one. This includes every ordering of the actual directions, so no overlapping family is missed.

The four other points on the two chosen lines cannot lie on another selected line: such a point would be an overlap and collinear with the overlap at 0 and the direction at infinity. For exact direction count m=2,3,4 this leaves 12,17,22 possible additional lines respectively. The two finite verifiers enumerate all subsets of these lines, require each of the m directions to occur, and impose both cap conditions on the overlap points. The exact maxima for 3r+2E-o in these overlapping families are 25,27,29. The m=2 equality E=o is also immediate since distinct lines in the same direction are disjoint. For m=1 there are no overlaps.

## Global count

Across the 40 fibers, sum r=12W, and sum o<=108-W because each overlap point is a distinct positive-weight point outside H. Each disjoint host contains exactly nine nonshort points, all outside H, and these points belong to distinct fiber holes: a nonshort direction is covered exactly once, by that disjoint host. Thus

    9(108-3W) <= 1080-36W+sum E,
    sum E >= 9W-108.

Summing the local 29 inequality gives

    2 sum E <= 29*40-36W+(108-W)=1268-37W.

Combining yields 55W<=1484, hence W<=26. The local 27 variant yields 55W<=1404 and W<=25. With at most two positive directions, E=o in each fiber, hence 9W-108<=108-W and W<=21. With one direction E=0, giving W<=12. No symmetry assumption is used.

## Reproducibility and current replay

The prior local archive checksums were all verified on this run. Both exact verifiers were rerun with exit code zero; each full stdout was byte-identical to its original local receipt. Independently generated Python line lists and monotone DFS agree profile-by-profile with C++ enumeration of every one of the 4,329,472 subsets (4,096+131,072+4,194,304), without overlap pruning. The source files published in this run match the locally executed Git blob hashes and were read back byte-for-byte.

- Python 3.13.5, command python verify-overlap-inequality.py, source commit edf85572042477e9cf21bbad0fb5ecfc05ca1d51, blob 7eeb48184288b7a6f8a76c9522015ca51a1f2a7a; source SHA256 3f9c4e285983cc6c01bd53982e0eb4f6c5b448279583b55b011400b9b494a1c6; stdout SHA256 b7ecda9e1c08b27988517c86e74dfd9145537eaccf1377ae75227c76d0b1dd07.
- GCC 14.2.0, command g++ -std=c++20 -O3 verify-overlap-inequality.cpp -o overlap && ./overlap, source commit 9c0facfb6b35a82f89cf7a3e0b8fb5fc50e90016, blob 2a872442ad737af77ad38f9fadd76601bfad409e; source SHA256 2345c838dedcf97146640ec9baa11d28e6b22745057ae97ef7fe8942e14a61e2; stdout SHA256 67561c3bc2e60e2f0fec93a5578873b8a204f20e93b0344c8ec0764aa425c0be.

The prior archive also contains small-singleton-count catalogues; those are separate auxiliary results and are not required for this weight bound. This theorem has not been Lean-kernel checked and does not resolve MO 460505.
