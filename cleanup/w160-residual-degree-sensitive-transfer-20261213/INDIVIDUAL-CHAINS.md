# W160: remove paired regions from the exact union and formalize chain certificates

Follow-up to CHAIN-SEGMENTS.md and PR #813. Original catalogue, reference halves, graph and rounding constructions belong to the W160 contributors; this is a scoped certificate simplification, not the root statement.

## Mathematics

Let d and e be the two nonnegative deficits of a complementary reference, with nonnegative thresholds a and b; an unusable half has threshold zero. At least one half is usable. If d+e ≤ a+b and both individual usable tests fail, every usable half has deficit strictly above its threshold, and every unusable half has deficit at least its (zero) threshold. Summing contradicts the paired test. Therefore the paired region is contained in the union of its usable individual regions. Adding all paired regions to the catalogue does not change its union, anywhere in the capacity simplex, and hence does not change any exact segment or polytope coverage attainable by the union.

An individual deficit is convex; its intersection with a segment is a closed interval. Any paired interval can be replaced by at most two individual intervals: pick a usable individual at the left endpoint; if it does not reach the right endpoint, compute its exact right exit. The other individual covers the remaining open interval by the union inclusion and covers the exit by continuity. Rational exit points follow from the finite supporting-cut calculation, so this requires no irrational joins. An exact chain of such individual intervals covers every real parameter between its first and last endpoints by elementary induction on its length.

This reduces the search family from 1566 regions to 1042 usable individual regions, without changing exact union coverage. It also permits a uniform one-threshold Lean certificate format. ChainRegions.lean formalizes the pointwise equivalence, finite interval gluing, convex deficit on an arbitrary subinterval and the individual chain certificate. These are candidate declarations pending native replay, not yet kernel acceptance.

## Exact readback computation

Pinned ResidualPairs.lean blob 37fe5529810407acac306edff43554329c0faf57, separate-deficits.json blob dda0761a74d5029a40fbfbc0f4470223a3513fcd and chain-segments.json blob ac4a81b58b3bc1aedef86854ceb9ac07fd8dc70c at 5fa14c5936718e915c35427a81893081e3f54cc3. A fresh BigInt execution converted both paired intervals in the 440 archived chains (pairs 186,347 and 279,369) to two individual intervals each. All 1324 resulting intervals passed 2648 direct endpoint inequalities, continuity and strict advance. No additional segments or whole cells claimed. The attached standalone Node verifier reproduces the conversion; its separate hosted replay is pending.

Replay: node verify-individual-chains.mjs ResidualPairs.lean separate-deficits.json chain-segments.json individual-chains.json

## Previous native receipt

Run 49093468870, job 151015005334: completed success. The workflow asserted 440 additional witnesses, 792 stalls, 5745 total and byte-equivalent JSON chain witness/stall arrays. Actual job log inspected: all 17 listed compiler axiom reports are exactly [propext, Classical.choice, Quot.sound]. This is acceptance of the prior 17 support declarations, not of the chain census as a registered Lean theorem. Whole-cell baseline remains 991/1006. Independent owner review remains required.
