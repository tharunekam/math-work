# Structural certificate-checker design after the accepted integer leaf

This is an implementation design, not a Lean acceptance claim. The current CheckLeaf, its accepted generic soundness theorem, and the frozen integer leaf stay unchanged. A new Boolean computation should imply that same proposition through an ordinary proved theorem.

## First isolated implementation

Add a separate FastMatrix module and FastCheckLeaf module. Keep the existing scalar/half-capacity conditions and prove a faster residual-matrix check first; the accepted leaf3 provides a direct paired benchmark with the same statement and data.

The executable matrix is a list of thirteen lists of thirteen integers. It is constructed by list cons/reverse and transformed by structural zipWith; no Array.push, array lookup, Finset sum, or Fin-indexed product lookup belongs inside the numerical accumulation loop. A representation predicate relates it pointwise to the accepted IMat, with both lengths checked/proved. The proof predicate may use Fin indices because it is not the closed calculation being evaluated.

Before accumulation, traverse List.ofFn d.products once. For each product, evaluate its two actual facet normals into thirteen-entry lists once, retaining its Nat weight. Use one paired list of (a_j,b_j). For each matrix row i, subtract 25*weight*(a_i*b_j+a_j*b_i) by a zipWith over that paired list. Coordinates and signed system rows remain the original facet definition. Apply the analogous 40000*weight update to each unconditional square and to each original half energy2 matrix. Begin with a 13-by-13 constant matrix 3200*den.

The smallest proof path is a generic fold invariant: the output represents the input matrix minus the finite sum of exactly the consumed weighted matrices. Prove the one-term zipWith step from elementwise list access; lift it by structural list induction; convert List.ofFn sums to the same finite sums used by residual. The endpoint is an equality with residual s g d, not a new polynomial convention. A separate list-all-nonnegative lemma then gives the final forall i j inequality.

Define FastCheckLeaf as the unchanged denominator/count/mixture/CheckHalf checks conjoined with the structural Boolean matrix-nonnegativity result. Prove fastCheckLeaf_sound : FastCheckLeaf s g d = true -> CheckLeaf s g d. Keep CheckLeaf and leaf_sound unchanged; derive the same conditional Good conclusion by applying accepted leaf_sound to fastCheckLeaf_sound.

## Proof boundary and scope

No decoder result, numerical timing, unchecked table, or external arithmetic becomes a premise. The cache is derived by ordinary definitions from s, g, and d. If a later raw-list cache is used for speed, its exact correspondence to the accepted structure must be established by the generic conversion theorem; accepting arbitrary cached matrices without this binding would be unsound. Every half still checks its original low and high duals and excluded pivot. Every square remains unconditional and is never added as a linear row. No positivity is assumed of square normals. The full ordered 169-entry matrix convention is retained.

A separate optional refinement is to prove residual symmetry and check only the 91 upper-triangle entries. This is independent of the list batching and should not be mixed into the first timing comparison. Another later refinement can batch sparse dual-coordinate sums if a phase-specific receipt shows that capacity checking materially contributes to the remaining time.

## Quantitative source-level work counts

The complete vertex packet has 98,746 product terms, 10,422 square terms, and 21,501 halves. The original formula refers to product facet coordinates 4*169 times per term when expanded independently by matrix entry; caching both vectors needs 26 coordinate evaluations per term. This is a reduction in the expression-level demand from 66,752,296 to 2,567,396 facet-coordinate evaluations. It does not assert that the actual kernel performs every expression evaluation separately: sharing, memoization, simplification, startup, and runtime primitives have not been measured.

There remain 16,688,074 product-entry updates for a full 169-entry accumulator, or 8,985,886 if a separately proved 91-entry symmetric check is later adopted. Integer multiplication/addition work is not removed by caching. The first benchmark should use the already accepted seven-half, 79-product, four-square leaf3 and separately record strict compilation and fresh kernel time for the same literal guard. The current Data step took about 12.7 and 12.5 seconds respectively, including all module work; no subphase attribution is justified yet.

## Gate sequence

First complete the current Leaf3 bridge retry. Then compile the new generic representation/fold soundness proof alone. Check the new Boolean computation on the exact unchanged leaf3 data and prove its implication to the already accepted CheckLeaf. Only after fresh kernel and literal-type/axiom checks and useful measured runtime should the implementation be extended to complete decoded trees. No complete 1,694-leaf activation is justified by this design alone.
