# Universal direction-affine feasibility through fourteen points

Research support for Erdos161.erdos_161.parts.i; not a solution of the Ramsey endpoint. Based on W163's full-fiber descent (0f3c4c3e4f93ef830d8450817f2190fd7c2ad0f2), dense-set criterion and thirteen-point theorem (d86eeacbae1cd91d4647549947652f918b6a8721), and W60's endpoint classification. Not a claimed new published theorem.

Use UF(A), direction matching E_u(A), matching circuits and the single-point extension criterion as in SMALL_FEASIBILITY.md. A minimal matching circuit has even size at least four, and a size-four circuit has endpoint set an affine 3-flat. The affine condition on a set of matching representatives is that their XOR lies in <u>, in addition to even cardinality.

## New two-outlier circuit rigidity lemma

Let A have cardinality 2 modulo 4. Suppose that for two distinct nonzero directions u,v each has exactly two unmatched vertices in A, and the full matching E_u(A) is an affine dependency in V/<u>. Then their unmatched vertex sets are equal.

Partition into cosets of H=<u,v>. Write n1,n3 for singleton and triple cosets, d for diagonally occupied pairs, p and q for pairs parallel to u and v, and f for full cosets. Counts of unmatched vertices give
  n1+n3+2(q+d)=2,
  n1+n3+2(p+d)=2.
Cardinality is n1+3n3+2(p+q+d)+4f=2 mod 4. These equations force precisely one of the following occupancy patterns outside the full/empty cosets:
- two singleton cosets;
- two triple cosets;
- one diagonally occupied pair.

Indeed p=q, and p=q=1 would give cardinality 0 mod 4; if n1+n3=2 their values must have the same parity contribution (two of one kind). The first and third patterns have identical unmatched sets for u and v. In the second pattern each triple coset contains one u-edge, each full coset contains two, and there are no other u-edges. Project any choice of u-edge representatives to V/H. The sum is the sum of the two distinct triple-coset labels, which is nonzero (characteristic two). This contradicts the matching dependency, whose representative sum projects to zero since it lies in <u>. This proves the lemma. It also shows that one full-matching dependency suffices, rather than assuming a circuit in both directions.

## Theorem: UF(A) for every |A| <= 14

It suffices to handle |A|=14, the other sizes by the previous theorem. If A has a nonzero translation stabilizer, descend by a full fiber of size at least two; the quotient has at most seven points, hence UF by the base case. In what follows A has trivial translation stabilizer. The only possible minimal matching circuit sizes are four and six.

**Case 1: a six-edge circuit exists.** Its endpoint set B is a twelve-point u-invariant set; the other two points p,q are not paired in direction u (otherwise A is u-invariant). The entire u-matching therefore equals this six-edge circuit. UF(B) follows from full-fiber descent to six points. For any other six-edge circuit of direction v, A has exactly two unmatched vertices in v (a seventh edge would imply nontrivial stabilizer). The rigidity lemma forces those vertices to be p,q; when v=u this is automatic. Consequently every six-edge circuit is contained in B.

Consider a four-edge circuit through either outlier. Its endpoints form a full affine 3-flat F. Its direction space cannot contain u: an outlier would then be paired with its u-translate in A. Thus F and F+u are disjoint. If F contained only one of p,q, the other seven vertices in B and their seven u-translates would give fourteen vertices of B, contradiction. Hence F contains both p,q, and B consists exactly of its six other vertices and their six u-translates. Then A lies in the affine 4-flat F union (F+u) and has density 14/16>3/4. The previous dense-set theorem gives even a direction-constant primitive. If there is no such four-edge circuit, all minimal matching circuits are contained in B. Apply the extension criterion twice (new circuits in intermediate subsets are also circuits of A, since minimality depends only on the chosen quotient points). Thus UF(A).

**Case 2: no six-edge circuit exists.** All minimal matching circuits arise from 3-flats. Zero or one such flat is covered by the previous single-flat criterion. For two distinct 3-flats F,G, their intersection has at least two points and is either a line or a 2-flat. If it is a line, the union has fourteen vertices, equals A, and has the common line direction as a nontrivial translation stabilizer, already handled. If the intersection is a 2-flat with direction H, the union U has twelve vertices, is H-invariant, and UF(U) follows by descent to three points. Its affine span T is a 4-flat consisting of three occupied H-cosets and one missing 2-flat M.

If another 3-flat K contains an outlier, it has at least six vertices in U, so K is contained in T (otherwise intersection with T is at most four). K intersects M, hence intersects it in at least a line by dimension count; all points in K outside U belong to A minus U, so both outliers must be in T. A then has density 14/16 in T and the dense-set theorem applies. If no such K exists, all minimal circuits are in U and the extension criterion applies twice.

This completes the proof. A minimal UF counterexample now needs at least fifteen vertices. The two-outlier lemma is valid in arbitrary finite binary dimension and may be useful in analyzing larger near-invariant supports. It is independent of the finite rank audit. This does not decide universal UF, much less the original $500 question. The Lean module checks the square-orbit arithmetic and local unmatched equality, not the complete geometric theorem; the full analytic argument is recorded here for integration.

Next step: |A|=15 permits three outliers and a six-edge circuit with three unmatched vertices. Analyze square occupancy with both boundary counts three, and examine configurations of three 3-flats meeting in lines. A useful stronger target is a rank-theoretic extension criterion for removing a set of vertices rather than just one. Preserve previous support results and do not post any of these as a prize solution.
