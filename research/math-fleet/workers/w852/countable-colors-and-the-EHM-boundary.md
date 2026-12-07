# The countable-coloring argument at the Erdős–Hajnal–Milner boundary

Let λ = ω₁ and α = λ^(ω+2). Identify α with λ² successive blocks of type λ^ω. The identification uses λ^ω · λ² = λ^(ω+2) and the lexicographic product convention that the outer factor indexes the blocks.

For a point (j, ξ) in the j-th block, give it the least positive integer n for which ξ < λ^n. Such an n exists since λ^ω is the supremum of λ^n over finite n. This defines one countable point coloring on the whole of α.

For a fixed n, the color-n class embeds into the lexicographic product consisting of λ² blocks of type λ^n. The embedding keeps both coordinates. Its image therefore has order type at most λ^n · λ² = λ^(n+2), which is strictly below λ^ω, hence below α. No single color class contains a full copy of α.

The coloring proves that countable monochromatic full copies cannot supply the general graph theorem at this ordinal. Passing from a coloring to a ray-free graph is a separate problem.

## The graph relation with additional axioms

Baumgartner and Larson showed that Jensen's diamond principle supplies a graph without an infinite path and without an independent set of the full order type for every ordinal α in [ω₁^(ω+2), ω₂). Larson proved under Martin's axiom that the positive relation holds for every limit ordinal below the continuum. If the continuum exceeds ℵ₁, the initial ordinal of its cardinal exceeds α because |α| = ℵ₁. The boundary instance therefore has opposite answers in these two relatively consistent settings. The registered problem asks for a classification of limit ordinals. The finite products of initial ordinals in the accompanying sources establish a different sufficient condition in ZFC once checked.

- James E. Baumgartner and Jean A. Larson, *A diamond example of an ordinal graph with no infinite paths*, Annals of Pure and Applied Logic 47 (1990). https://doi.org/10.1016/0168-0072(90)90013-R
- Jean A. Larson, *Martin’s Axiom and ordinal graphs: large independent sets or infinite paths* (1990). https://doi.org/10.1016/0168-0072(90)90015-T
- The UC San Diego Erdős archive states the quantifiers and the diamond interval explicitly. https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/InfinitePaths.html

## A uniform ceiling from Milner–Rado

For every infinite initial ordinal κ and every α below its successor cardinal, Milner and Rado cover α by countably many sets whose nth order type is at most κ^n (ordinal exponentiation). Assigning each point to its first covering set makes this a point coloring. When κ^ω ≤ α < κ⁺, every color class has order type strictly below α. Thus the finite powers defined in the positive family approach a sharp ceiling for the countable-coloring strategy at each cardinal of uncountable cofinality. At κ=ω₁ the original EHM graph theorem already reaches past that ceiling. The graph partition relation and the stronger countable point partition relation therefore separate already in ZFC at ω₁^ω.

- E. C. Milner and R. Rado, *The Pigeon-Hole Principle for Ordinal Numbers* (1965). https://doi.org/10.1112/plms/s3-15.1.750
- J. D. Monk, *Set theory following Jech*, Proposition 1.41 (2024), gives the explicit ordinal bounds. https://euclid.colorado.edu/~monkd/jech.pdf
