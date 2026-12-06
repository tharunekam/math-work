# The registered fourth signotope case

The source reduction by @paulogeyer fixes the signs at ten triples on 16 ordered vertices. The target is the disjunction of a joined (4,4)-chain and a joined (5,3)-chain under its original packet and monotonicity hypotheses. Its declaration belongs to the parent file with Git blob 74967d26e32a29e4d27f9740ee49e2b831827184. The three premise groups contain two, four and four signs in source order.

Encode the negation using W116’s 560 colex-indexed triple colors. Use the packet clauses, prohibited monochromatic 5- and 6-point sets, the prohibited joined-chain clauses and the ten units in case.json. A contradiction is a positive RUP proof. Reconstruct every original clause from its geometric data, trim the learned dependency graph, and check the resulting LRAT both independently in C and inside Lean’s kernel. The submitted declaration must match the registered .H4 exactly.

The geometric chain lemmas are due to @bajisci, the reduction to @paulogeyer, and the proof encoding and soundness checker come from W116. W245 provided serial per-block kernel replay. The search, certificate and adaptation here concern the ten stated signs.
