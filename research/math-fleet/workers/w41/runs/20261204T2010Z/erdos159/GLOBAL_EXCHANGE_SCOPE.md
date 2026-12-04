# Global exchange helper scope

`C4GlobalExchange.lean` imports the checked research baseline
`C4IndependentCounting`. The filename identifies the research route; none
of its new theorems assumes C4-freeness.

For a finite simple graph, a maximum independent finite set `I`, and an
independent finite set `J` disjoint from `I`, the file proves

`J.card ≤ (anchorSupport G I J).card`,

where membership in `anchorSupport G I J` is exactly
`v ∈ I ∧ ∃ w ∈ J, G.Adj v w`. This is the finite set of neighbors of `J`
lying in `I`, with the graph's actual adjacency relation.

The more general helper proves `J.card ≤ T.card` when `T ⊆ I` contains
all such neighbors. Its proof constructs `(I \ T) ∪ J`, verifies its
independence, and uses the actual `SimpleGraph.IsMaximumIndepSet.maximum`
cardinality inequality. Disjointness ensures no outside vertex is lost
in the replacement. The exact support theorem instantiates this helper
with the filtered support itself. A separate specialization accepts
support containment directly.

Maximum cardinality is essential. Mere maximality does not supply the
comparison with the replacement set. Empty sets and an empty graph are
included, without extra nonemptiness or degree hypotheses. There is no
decidable-adjacency assumption in the public theorem types; classical
decidability is confined to the finite-set construction and proofs.

`GlobalExchangeAxiomGuard.lean` spells out the full hypotheses and
conclusions, checks support membership, and requests `#print axioms`
for the definition and every theorem. The files contain no placeholders
or custom axioms. Compiler execution and the resulting axiom report are
separate integration obligations for the root worker; this note does
not claim that a draft has passed Lean.

No edge-deletion estimate, random-subset expectation, fixed exponent
gain, or solution of `Erdos159.erdos_159` is claimed by this helper.
