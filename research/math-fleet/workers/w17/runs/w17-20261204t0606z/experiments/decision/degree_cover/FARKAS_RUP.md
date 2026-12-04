# A solver-independent clone-capacity cover at maximum degree 341/1000

Use the literal Vega graph with 16 vertices in core-then-outer order. Write xᵢ=1000wᵢ. The domain is given by xᵢ≥0, ∑xᵢ=1000, each neighborhood sum≤341, each maximal independent set sum≤400, the first eight entries summing to at most 500, and m(38144)≤m(27136). The certificate covers the entire closed rational polytope, including weightings with zero entries and exact threshold equalities.

The 266 seed halves yield 295 profiles. A profile gives pairwise disjoint vertex groups C with integer quotas h>0 totaling 500. If all m(C)≥h, assign mass h·xᵢ/m(C) within C and zero outside the groups. Every coordinate is between zero and xᵢ and the total is 500. The ordered graph energy is bounded by the sum of h_C h_D over ordered pairs of groups having at least one edge between them, with internal edges handled by C=D. The checker reconstructs all quotient graphs. Their largest scaled energy is 39,980, strictly below 40,000. Dividing by 1000² gives a fractional half of energy below 1/25.

It remains to exclude the simultaneous failure of all profiles. The input clauses are the domain inequalities and one clause per profile asserting that some quota fails strictly. The standalone verifier reconstructs all 361 clauses directly from the graph and witness table.

The JSON proof has three arrays.

- Each atom is a length-17 integer vector defining T(x)=a₀x₀+⋯+a₁₅x₁₅+b. A positive literal denotes T≥0 and its negation denotes T<0.
- Each arithmetic row gives a disjunctive clause and a positive integer multiplier for each literal. Falsifying every literal gives inequalities T<0 or −T≤0. Summing with the multipliers cancels all sixteen variable coefficients. A positive constant is contradictory, and zero is also contradictory when a strict inequality participates. The 2,845 certified rows each have at most 17 literals, all multipliers lie between 1 and 10, and 920 rows use the strict zero case.
- Each propositional row gives a clause and ordered indices of earlier clauses. Assume the target clause false. Every indicated clause except the last has exactly one unassigned literal and forces it true. The last has all of its literals false. Consequently the target follows. The last target is the empty clause. There are 851 checked propositional rows and 33,668 explicit unit-propagation hints.

Run `node verify_clone_proof.js degree341-certificate.json clone_cover_proof.json`. The verifier uses BigInt for all arithmetic combinations and checks the graph data, clone-profile construction, input clauses, Farkas coefficients and complete propositional refutation. It does not invoke an SMT solver or LP oracle. The optional Python generator uses libz3 to propose theory clauses and a propositional skeleton, and SciPy to suggest the Farkas multipliers. The independent checker validates the resulting proof without trusting either proposal.

This certificate establishes a full degree-bounded region. A Lean kernel proof of this new cover and coverage outside the specified degree bound remain separate work.
