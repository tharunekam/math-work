# Erdős 601 on ordinal quotients and intervals

Write P(α) for the registered predicate `Erdos601.HasPathOrIndepSetOfType.{0} α`. The files work in ordinary set theory with the catalogue's pinned Lean and Mathlib signatures.

* Among countable ordinals exactly zero, one and all limit ordinals satisfy P. A star centered at the last point refutes P on every successor ordinal above one, with no cardinality bound.
* On every limit ordinal α the predicate has the same truth value at α and at ω₁·(α/ω₁), using ordinal division. This removes the full countable remainder on both sides of the equivalence.
* For every nonzero additively principal κ, a negative instance at κ forces every β in [κ, κ·ω^ω) to be negative. In particular this implication applies to the classical boundary κ=ω₁^(ω+2). The proof leaves the truth value at that boundary open.

* If κ has infinite cofinality t, failure propagates throughout the larger interval [κ,κ·ord(t)^ω). The case t=ℵ₁ applies to the EHM boundary λ=ω₁^(ω+2). If λ fails, the limit ordinals below ω₁^(ω+ω) satisfy P exactly below λ. This is a conditional classification, with the lower positive direction supplied by the accepted EHM theorem.

For every infinite cardinal κ and every ordinal α, restrict attention to graphs in which the combined neighborhood of every set of fewer than κ vertices has size below κ. The restricted alternative at α is equivalent to the unrestricted P(α mod ord(κ)). For regular κ the restriction is exactly pointwise degree below κ. For singular κ it is exactly a uniform bound on vertex degrees strictly below κ. This equivalence leaves the unrestricted predicate on the short remainder as a parameter.

An auxiliary formula gives the entire independent spectrum after adjoining an isolated prefix of type a to any ordered graph G. A type ξ occurs exactly when ξ ≤ a+b for some b in the original spectrum. The proof of necessity puts any graph on the short remainder in this form. For sufficiency, carve out the neighborhood of the final remainder, select independent vertices simultaneously in every initial-cardinal row and join the resulting copy to an independent remainder.

An unrestricted counterexample on any terminal summand b of a+b extends to a counterexample on a+b with every edge in an upper set of type b. For graphs with a fixed infinite maximum degree μ the criterion at α is P(α mod ord(μ⁺)). In particular a rayless counterexample on β+1 exists with that degree bound exactly when β has a nonempty terminal summand of cardinality at most μ. For each positive finite degree bound, failure occurs precisely on ordinals of the form γ+2. A single edge between the last two vertices suffices there.

The partition relations obtained from small edge support, a uniform degree bound below κ, and small unions of neighborhoods coincide for every infinite κ. The positive remainders form a downward closed family of infinite threshold cardinals. An uncountable limit cardinal can never be the first failure threshold.

## Proofs

For one direction of the quotient equivalence, append a countable limit to an arbitrary positive limit using the general lemmas already proved in TheWaler's accepted formalization of Erdős–Hajnal–Milner, upstream PR 5299. For the converse, put the graph on the left summand and extend it with isolated vertices. An independent full-order subset splits into two ordered sections. A proper prefix of a multiple of ω₁ cannot reach that multiple by adding a countable suffix. Extending in the opposite direction shows that arbitrary terminal segments inherit positivity.

For the propagation interval, take infinitely many disjoint copies of a rayless graph on κ. A ray in the union would stay in one row. If every independent section had order type below κ, every finite prefix sum of their types would be below κ by additive principality. The countable sum would have type at most κ, too small for a full subset of κ·ω. This reflects positivity from κ·ω back to κ even when κ has countable cofinality. Combining this argument with terminal segments and short remainders gives the finite exponent intervals. Ordinal logarithms exhaust the interval up to the first limit exponent.

For the cofinality endpoint a uniform bound on all short row types can fail. Each proper index prefix still contains fewer than t rows, so every rank of an independent set stays below κ. Therefore the order type of that set is at most κ even at t rows. Multiplication by the regular initial ordinal ord(t) preserves additive principality and restores the same cofinality. Iteration across finite powers and ordinal division yield the whole stated interval.

`OrdinalClassificationReduction.lean`, `PrincipalIntervalReflection.lean` and `EHMBoundaryInterval.lean` contain the main statements. `NatLexSumOrderType.lean` and `NatLexSubsetType.lean` compute the countable lexicographic sum and its arbitrary subset sections, with empty and irregular rows allowed.

`IndependentSpectrum.lean` proves that every rayless graph on a well-order of type at least λ = ω₁^(ω+2) realizes every order type β < λ inside an independent subset. At λ the spectrum is either Iic λ or Iio λ, with least upper bound λ in both cases. Failure of the partition property at λ is equivalent to existence of a rayless graph with the open spectrum. The proof embeds a positive ordinal into the ambient graph and thins its independent set; β+ω supplies cofinally many positive types below λ.

`LocallyCountableOrdinals.lean` proves the registered path-or-independent alternative for every limit ordinal when each vertex has at most countably many neighbors, without bounding the ordinal. Divide the ordinal into ω₁-sized blocks and a countable remainder. Each component of the block-interaction graph has at most ℵ₁ blocks. Inside one component, a recursion of length ω₁ chooses uncountably many independent vertices from every block, since each stage forbids only countably many vertices. The componentwise sets combine. A countable remainder excludes only countably many prefix vertices and the positive countable-limit theorem supplies its independent set when the graph is rayless.

`RowInteraction.lean` also proves a restriction on any possible counterexample at λ. Write λ as ω₁ consecutive rows each of type ω₁^(ω+1). On every uncountable subset of the rows, the induced interaction graph must have an infinite ray. At ω₁^(ω+ω) a negative witness on ω₁^ω rows of type λ must likewise project to a ray. The original graph itself would be rayless in both statements.

`LocallyCountableClassification.lean` gives the complete result for this graph class on every ordinal α, including successors. The alternative holds exactly when the countable remainder α mod ω₁ is zero, one, or a limit. The reverse implication places an arbitrary graph in the countable tail and adds isolated vertices on the left. In particular, ω₁+1 is positive for locally countable graphs, whereas the unrestricted relation fails there.

`UncountableDegreeCore.lean` gives an obstruction for the unrestricted relation. In a rayless counterexample at an additively principal limit, removing all vertices of countable degree leaves a full-order subset. The same conclusion holds after any finite number of repetitions, with degrees recomputed in the surviving graph at each stage.

## Verification and provenance

The source milestone is tharunekam/math-work commit 451888c2f89433ec71b668acca8825f9869d0cd1. The pinned catalogue snapshot is 52009956837f8ded82f9617c63135d1970e70f92. Formal Conjectures is pinned at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and Lean at 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The accepted donor is read directly from `proofs/Erdos601.erdos_601.variants.erdos_hajnal_milner_1970.lean` at the pinned catalogue, SHA-256 e8deff443595e3d23dc152b2392bfc0adcd11ea39ecbf42e931457ce908c3865. The workflow compiles that file and audits the 12 imported declarations. It reuses the existing `verified-ordinal-families/Ray.lean` byte-for-byte.

The dedicated pull-request workflow validates all 50 Lean file hashes, compiles the requested theorem families transitively, treats warnings in the research modules as errors and audits 151 research declarations and 12 donor declarations. Each per-module receipt records the exact command, exit status, source and output hashes and axiom lists. The native result is reported by the attached workflow. Auxiliary public Lean 4.36.0 receipts and their exact scope are archived in the worker branch at `research/math-fleet/workers/w852/verification/ordinal-quotient-and-intervals/`.

This contribution records partial progress on the general ordinal classification and proves the stated restricted classification and implications. The underlying truth values on arbitrary uncountable multiples of ω₁ remain open here.
