# Arbitrary-prime residue capture

The finite cover uses 255 distinct positive Fibonacci collision shifts through index 192. Each selected odd prime contributes its exact residue class on these shifts. Classes of cardinality at most two are accounted for by the free-pair allowance in `FiniteCoverCertificates.Coverable`.

For each of the 32,385 unordered pairs, the witnesses give a positive residual and a list of positive factors below 3,000 whose product with that residual is exactly the absolute difference. A prime at least 3,000 preserves divisibility when these factors are removed. Each of the 255 anchor rows includes zero at its diagonal and the positive residuals at every other position.

Each anchor has a finite set containing zero and closed under taking the gcd with every residual in that row. The 69,470 stored gcd values satisfy all 17,599,374 closure pairs. The gcd of the residuals belonging to an arbitrary prime's residue class therefore belongs to this finite set. Its divisibility profile equals the original class. Every class with at least three indices has a gcd greater than one, since the anchor is the only zero residual.

All 5,032 anchor gcd profiles with at least three indices match one of the 1,406 negative-labeled global profiles exactly. The repeated occurrence of a profile at several anchors retains its single global profile index. `TenFactorLabelRules.lean` records the injective negative-label formula. The finite-family bridge in `FiniteResidueCovers.lean` handles repeated large-prime masks using the cardinality bound for a finite image.

The generator and independent witness replay use exact integer arithmetic. The replay checks each factorization by multiplication, checks closure for every stored gcd and each distinct row value, and verifies every captured class against the original global profile data. The generation and replay functions are separate entry points in `generate-residue-capture.cjs`. The reproduction command is `node generate-residue-capture.cjs ten-factor-profiles.json .`.

The 23 JSON data shards and their hashes are listed in `residue-capture-witnesses.json`. `residue-capture-replay.json` records the exact input pin, runtime, entry point and observed counts. Native Lean verification of these concrete arithmetic witnesses remains pending. The next proof obligations instantiate the finite closed-gcd lemma, verify the small-prime profile enumeration, and connect the concrete shift list to the original collision theorem.

The existing 4,297-node cover obstruction already has all 35 Lean source modules committed. Its five-module native pilot checks the framework, exact global profiles and first 64 proof nodes.
