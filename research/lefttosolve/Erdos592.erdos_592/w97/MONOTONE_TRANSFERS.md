# Monotone pullbacks at the cubic ordinal

Let `α = ω^(ω³)`. Let H be a triangle-free graph on a well-order B and let f from α to B be nondecreasing. Join x and y in the pullback exactly when H joins f(x) and f(y). Write D for the image of f with its inherited order and Fᵥ for the fiber over v in D.

**Fixed-map criterion.** The pullback has no independent subset of type α if and only if both of the following conditions hold.

1. There is a single θ < α with ot(Fᵥ) ≤ θ for every v in D.
2. The graph induced by H on D has no independent subset of type α.

Whenever these conditions hold, D has order type α.

**Product bound.** If θ, δ < α, choose p, q < ω³ with θ ≤ ω^p and δ ≤ ω^q. Such exponents exist because ω³ is a limit and ordinal exponentiation to base ω is continuous. The ordinal ω³ is additively indecomposable, so p+q < ω³. Thus θ·δ ≤ ω^p·ω^q = ω^(p+q) < α.

**Necessity.** A full fiber is independent by looplessness. If every fiber has type below α but there is no common bound below α, put κ = ω^(ω²). The sequence κ^n has supremum κ^ω = α. Recursively choose a fiber whose order type exceeds κ^n and all the previously chosen fiber types. This is possible at every finite stage and gives distinct image vertices vₙ. Infinite Ramsey for pairs gives an infinite independent subsequence of the vₙ because a clique of three is excluded. The union of the corresponding fibers is independent and has type at least κ^n for unbounded n, hence exactly α. This proves the uniform bound in condition 1.

Each fiber is convex and distinct fibers are ordered as their image vertices. Choosing the least element of each nonempty fiber gives an order embedding of D into α, so ot(D) ≤ α. It also lifts every H-independent subset of D to an independent subset of the same type in the pullback. This proves condition 2. Under condition 1, summing the fibers in image order gives α ≤ θ·ot(D). The product bound now forces ot(D) = α.

**Sufficiency.** For any independent Y in the pullback, f[Y] is independent in H. Each fiber of the restricted map has type at most θ. Summing in the order of f[Y] gives ot(Y) ≤ θ·ot(f[Y]). By condition 2 and ot(D) ≤ α, the latter image has type below α. The product bound gives ot(Y) < α.

**Consequence for the known counterexamples.** A triangle-free graph H admits a monotone pullback witnessing the cubic negative relation exactly when H induces such a counterexample on some suborder of type α. Necessity follows from the criterion. For sufficiency, use the order embedding of α onto that suborder, whose fibers are singletons. In particular, a graph on the Specker carrier ω³ cannot work by any monotone pullback. For the four-summand countergraph on ω^(ω⁴), its known property guarantees an edge in every subset of type ω^(ω⁴). A monotone transfer requires a suborder of type ω^(ω³) in which every subset of that smaller full type contains an edge.

The fixed-map criterion and its consequences above are deductions in this note. For arbitrary maps, Galvin and Larson's Theorem 2 gives a separate obstruction to pinning the cubic ordinal to ω³. Such pinning would require the image of every full suborder to have the entire target type. That theorem leaves open the possibility of a nonmonotone pullback tailored to a particular graph. [Galvin and Larson, *Pinning countable ordinals*, pp. 357–359](https://doi.org/10.4064/fm-82-4-357-361) · [Checked four-summand countergraph and full-type hypothesis](https://github.com/tharunekam/math-work/blob/7303d82acc75f331a6d3dc1cbd799ba312f70c2f/research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/lean/W19FourCoreNegative.lean)
