# Verified external cover for degree at most 341/1000

For nonnegative normalized weights on the literal 16-vertex graph, suppose every weighted degree is ≤341/1000, every independent set has mass ≤2/5, core mass is ≤1/2 and the stated outer balance holds. Then a bounded half of ordered energy ≤1/25 exists. By the verified half-to-mask lemma the required type of mask/pivot exists. This enlarges the degree threshold on the admissible H1 domain; the older kernel theorem at 13601/40000 required no independent, core, or balance premise.

The file cover_341.json enumerates 266 rational half vectors, grouped into 295 sufficient lists of class capacities. For each list the finite verifier checks exact half mass, a partition of the selected groups, and the ordered energy of the quotient supergraph including any loop. When a weighting has the required capacity in each group, filling the assigned mass proportionally within each group gives a feasible half with cost bounded by that quotient. The companion SMT2 file asks for weights satisfying the above hypotheses and failing every listed capacity pattern. Z3's exact QF_LRA check returned UNSAT. A second invocation regenerated the exact stored query byte for byte, checked all 295 groups and returned UNSAT. Neither that verdict nor this separate external computation is a Lean kernel acceptance of the whole target.

From the parent decision directory:
```sh
python3 degree_cover/replay_degree_cover.py degree_cover/cover_341.json degree_cover/degree_341.smt2
```
The search oracle is optional for replay. To regenerate a search, compile half_oracle.cpp in degree_cover as half_oracle, and place the parent decision directory on PYTHONPATH so that the generator can import equality_face.
