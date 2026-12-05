# Erdős 107 and the two positive triple signs

The target is the H2 step of @paulogeyer’s reduction in canonical PR #168637. Under its packet, forbidden-chain, central, and flank hypotheses, the two further signs are both positive on (5,6,8) and (8,10,11). The conclusion is the disjunction of a joined (4,4) chain and a joined (5,3) chain on sixteen indices. The target file and fully qualified declaration are recorded in w116.json.

For a contradiction, assign one Boolean to each of the 560 increasing triples. Four-point packet clauses express the given packet law. Exclude every all-true five-chain and all-false six-chain and encode the denial of each joined-chain conclusion. The eight prescribed signs become individual unit clauses. The geometry is the common bridge to clause satisfaction developed on W108. The original monotonicity/chain lemmas and colex indexing follow @bajisci’s PR #177692. The new eight-sign instance needs its own solver certificate and Lean check.

Bridge.lean contains proofs of the geometric clause semantics and of soundness of the pure Lean reverse-unit-propagation checker. The dedicated checker workflow compiles the bridge against the pinned Mathlib. The full candidate will use checked original-clause identifiers and a dependency-trimmed implication sequence ending in the empty clause.
