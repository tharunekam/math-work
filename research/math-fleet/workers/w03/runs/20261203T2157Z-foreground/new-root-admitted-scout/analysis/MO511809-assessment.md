# MO 511809 and the minimum enclosing quadrilateral

Nandakumar R asks how to decide whether a least-area quadrilateral enclosing a finite point set in general position is convex. The source gives a seven-point example with a reflex enclosing quadrilateral of area below its convex hull. It explicitly distinguishes deciding convexity from constructing an optimizer. Its earlier linked post observes that degeneracy can matter even for points in general position.

Primary source [MathOverflow 511809](https://mathoverflow.net/questions/511809/to-decide-whether-the-least-area-quadrilateral-containing-a-set-of-points-on-the). Earlier source [MathOverflow 488179](https://mathoverflow.net/questions/488179/the-least-area-quadrilateral-containing-a-set-of-points-on-the-plane).

## Exact admitted formulation

The accompanying `mo-511809.lean` is the complete byte-for-byte canonical statement from commit `f1a34071ad0657e6e699f9d8ecd1e800b7a765d5`, Git blob `5260985512edba9558a20f86180dcb79c8b5d006`, SHA-256 `50c10dc84d880be990970c9304846d4c8831b61466d0f4148196d626c9080ea2`. The statement credits @davidNbreslauer. It strengthens the source's general-position instance to *every* list of real point pairs, and fixes the real arithmetic and comparison model. The two Boolean switches make the behavior at ties, degenerate inputs, and unattained infima precise.

```lean
theorem main : ∃ compile : ℕ × Bool × Bool → Program, Computable compile ∧
    ∀ (s : List Point) (closed convexQuery : Bool),
      (run s (compile (s.length, closed, convexQuery)) = 1 ↔
        hasMinimizer s closed convexQuery)
```

The candidate quad is the union of closed triangles abc and abd. Proper admissibility requires c and d strictly on opposite sides of ab, and a and b off line cd. With `closed=true` it only requires the product of the first two orientations to be nonpositive. That includes repeated endpoints. The objective is the sum of the absolute determinants of these triangles, i.e. twice their area in the proper case. A queried candidate must minimize this quantity over *all* admissible enclosures of the chosen convention, regardless of competitors' convexity. Asking for a convex and a reflex minimizer in separate queries can give two yes answers in a tie, or two no answers under nonattainment. Programs have integer opcode/operand-index triples, read the input coordinates, and form 0, 1, addition, subtraction, multiplication, and strict comparisons as real-valued 0/1. Registers are newest-first. There is no division instruction.

## Geometry that can be compiled directly

- Membership in a nondegenerate closed triangle is characterized by the three orientation signs, using the sign of its determinant. In a zero-area triangle one instead tests the union of its three edge segments. Segment membership uses a zero determinant and a nonpositive dot product of the displacements to the endpoints, and still works when its endpoints coincide.
- Let U be the union of abc and abd. It is convex exactly when it contains the segment cd. Indeed, a convex combination of the four vertices splits into a combination of a point of ab and a point of cd. If cd is in U, any such point on cd belongs to at least one constituent triangle, which also contains ab. This gives the whole convex hull.
- For strictly opposite c and d the preceding test reduces to checking whether cd intersects ab, hence to the sign of the product of orientations of a and b about cd. If a=b, convexity reduces to collinearity of a,c,d. For a distinct from b and both determinants zero the union is collinear and convex. If exactly one determinant vanishes, convexity reduces to whether the collinear apex is on the base segment ab. Each case is a fixed Boolean combination of polynomial signs.
- Replacing absolute values by sign cases and unrolling the membership test over the n input points now gives a quantifier-free test for any *specified* q, and a quantifier-free comparison of the objectives at specified q and t. Thus a useful reduced decision problem has just eight existential coordinates for q, followed by eight universal competitor coordinates for t; the 2n input coordinates stay free.

## Where a complete decision proof enters

An effective real-closed-field quantifier eliminator on that integer-coefficient ordered-ring formula gives a computably generated quantifier-free formula in the input coordinates. Boolean operations on 0/1 can be emitted arithmetically, e.g. negation by 1−x and conjunction by multiplication. Integer polynomial signs require only the stated opcodes. Constructing syntax, fixed-length input tests, and these instructions is uniform in n and both bits. A fully proved executable eliminator or a proof that the eliminator is computable is needed; a term of the form `Classical.choose` selecting formulas separately does not establish the demanded `Computable compile`.

A more geometric Cramer-rule algorithm would have to prove that its finitely enumerated contact systems determine a global minimizing quadrilateral of each requested type whenever one exists. Point-in-triangle tests only resolve feasibility once the eight coordinates of a candidate have been chosen. Cramer's rule solves linear systems, whereas the orient and area comparisons contain products between unknown vertex coordinates. Comparing convex enclosures of the convex hull alone omits the source's example. Classical polygon results for convex circumscribing polygons, and for nondegenerate concave quadrilaterals containing a *simple polygon*, do not by themselves supply this finite-candidate theorem for an arbitrary finite point set and the closed convention.

The pinned Mathlib includes convex-combination lemmas and real-closed-field algebra. The independent Lean evaluation problem describes general quantifier elimination as beyond its pinned Mathlib. Its benchmark asks for quantifier-free equivalent syntax, and some submissions keep their source private. The existence of a separate benchmark is not evidence that a permitted imported computable eliminator is present.

References: [Lean evaluation's real-closed-field problem](https://lean-lang.org/eval/problems/rcf_quantifier_elimination/), [primary proof of an effective elimination algorithm](https://lmcs.episciences.org/844), [minimum-area concave quadrilaterals for simple polygonal input, §5](https://www.cs.tufts.edu/research/geometry/pdf/shortest-paths-help-solve.pdf).

## Eligibility observed

The direct admitted source read succeeded. An all-state exact-ID PR search found the statement PR 140428. The local coordination snapshot at revision 1530 (23:03:35 UTC) had no corresponding target or assignment. The current site/queue/desk state was not verified, so these observations do not clear the target for a claim. No compiler run or claim was made.
