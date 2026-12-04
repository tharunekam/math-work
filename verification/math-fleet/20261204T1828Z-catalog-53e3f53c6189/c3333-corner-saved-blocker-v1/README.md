# Exact saved northwest catalog blockers

This candidate connects the final 662 original catalog clauses, rows 55858–56519, to the physical pattern predicates. Its sources and finite extraction are prepared; the six Lean reports are pending.

The saved clause lists retain their exact input order, variable IDs and signs. A separate 662-entry array labels each row by a member of the existing 658-pattern Lean catalog or one of the four two-hole patterns. Original indices 26, 27, 230 and 231 label the two-hole rows. Every other original row maps to its exact PatternIndex.

The closed proposition `saved_rows_match` compares the Finset of literals in each saved list to a computable expected Finset. For a three-hole pattern S the expected literals are precisely negative holeCode(p) for p in S. For a two-hole pattern they are those negative literals together with every positive holeCode(p) for p in region minus S. This avoids comparing any list constructed by the noncomputable Finset.toList operation.

The generic `row_physical` proof finds an actual satisfying literal. A missing three-hole pattern has a cell outside the actual three-hole set. A two-hole pattern cannot contain the three actual holes, so an actual hole outside it supplies a positive literal. `saved_blockers_physical` applies this argument to every saved row under one numerical assignment whose hole bits agree with physical membership. It neither assumes the desired catalog-membership conclusion nor supplies an UNSAT assumption.

The extractor independently matches every saved row's literal set with the pinned Lean catalog and exact four double patterns before generating the candidate. The input CNF, archive, PatternCatalogIndex source and exact slice hashes are recorded in SAVED-BLOCKER-SOURCE.json. The kernel must still validate all six requested declarations.
