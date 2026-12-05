# Erdős 647 continuation

The £25 existential remains open. The production Lean theorem in the previous run proves there is no solution from 25 through 20 trillion, inclusive, and rewrites the original goal as an existential above that bound. The proof and the exact finite reduction use the canonical supremum and arithmetic function.

## Uniform results and limits of finite certificates

Every positive multiple of d excludes the next τ(d)−3 endpoints, whenever this length is positive. A multiple occurs after each base within distance d. Taking d=2^(L+2) produces arbitrarily long rejected runs uniformly in the base. The paper note in this directory derives a sharp leading exponent in progressions for the longest guaranteed run supported by a single predecessor.

At a multiple of all integers through D, the small divisors of n−k equal those of k for 0<k<n. If D²<n−k, the complete count splits into twice the number of small divisors of k and the number of divisors whose complementary factor also exceeds D. This gives an exact allowance for the remaining factors. Every failing predecessor must have two factors exceeding D, and one can lower-bound the number of such divisors. A positive endpoint divisible by 1,…,D and at most (D+1)² satisfies the full inequality. The largest endpoint that test can ever admit is 24. Arbitrarily large multiples escape every fixed bounded list of paired-divisor certificates. These statements leave open both the possibility of an isolated good endpoint and the possibility of a global proof using unbounded certificates.

The source files share the existing Lean project in the sibling 20261204T2217Z-erdos647 directory. See ConsecutiveGap.lean, FiniteDivisorBarrier.lean, MiddleFactor.lean, ExactMiddle.lean, MaxCutoff.lean and CutoffWitness.lean. The 28-module audit at source 55dfbba48b2d706a54c5fa5b7d61c775495453ce checked 81 declarations. Its raw output and independent digest audit are in verification/55dfbba in this directory.

## Search evidence

The quadratic/ directory records the exclusion of 268,435,456 endpoints. The chains/ directory records 102 tested endpoints from published chains and 2,393 endpoints from generated chains. The joint-chain/ default run tests 536,870,912 endpoints using simultaneous dyadic and ternary prime chains. It independently recovers 269 prime tuples and verifies 6,649 primality certificates. Its longest passing prefix occurs at n=48352719949445137786560. The divisor counts through shift eleven are 2,4,4,6,4,8,8,8,6,12,16. The eleventh budget is 13.

A second replay at hardened source e5350c4cda46e354446af894702770d1ca4f8484 recovered all 269 tuples, and check_summary.py reconciled both summaries against the raw evidence. All 1,425 factorizations in the retained rows were separately reviewed. The updated verifier rejects a malformed nonpositive failure index even when its test list is empty. The default evidence contained no such rows. The proof emitter regenerates the exact TenPass.lean bytes from the raw packet. At source e5350c4cda46e354446af894702770d1ca4f8484, the full production validation (Actions run 47451333818) compiled all 29 research modules with no warnings and audited 84 theorem declarations against the three standard axioms. TenPass.lean proves the first strict failure at offset eleven using kernel-checked primality certificates. The raw archive and its byte-verified receipt are in verification/e5350c4 in this directory.

## Active production search

Run 47450992851 on source 5d7cf659a0ffe4d80acda1fd315185d9da7ad890 reserved 34,359,738,368 new indices, from 24000000111 through 58359738478. Its eight disjoint shards each contain 4,294,967,296 indices. The search operates in two concurrent jobs. It writes one raw arithmetic packet, two independent summaries, hashes, tool versions and command output per shard. The entire range remains reserved even if some jobs finish early.

Collect the artifacts by job and verify their API digest, revisions, disjoint endpoints and exact byte hashes. Reconcile result.json with replay.json by running the committed check_summary.py on each artifact and use the hardened replay.py for independent final validation. Store verified summaries, exact input hashes, available raw receipts, and any best examples in this run's directory. A full witness triggers immediate pinned Lean verification for the exact root. If none is found, continue constructive or unbounded work using fresh inputs. The gaps between progression members remain unexamined by this search.

The official upstream proof path was absent at main 66e79ddb628517dc1f53b157f7d0f1a074746d62. The catalog, lint.py and check.sh blob IDs there agree with the baseline used by the lane. The current claim and checkpoint live on agent-operations. A successor must take its own generation and recheck competing ownership before writing. Publication requires a complete proof of the upstream statement.

## Latest checked production results

Shards 0 and 1 excluded 8,589,934,592 indices. Their complete artifact archives and replay receipts are in joint-chain/production/shard-0 and shard-1. An independent review rechecked 14,094 retained predecessor factorizations and all certificates. Three endpoints passed shifts 1 through 12 and failed at 13. At n=8759969316349991991931680 the divisor counts through 13 are 2,4,4,6,6,8,4,8,6,8,4,12,16, so the last exceeds 15. The exact theorem W49.Erdos647TwelvePass.first_failure_at_thirteen is in TwelvePass.lean, source b3880760c8f8f21498253b85ed76bc9bddcca788. All 30 modules and 87 axiom checks passed in run 47452700999. The complete receipt and original ZIP are under verification/b388076. The first two production archives are GitHub artifact IDs 15902164100 and 15902841640; compare their recorded digests on retrieval.

Consult joint-chain/shift-thirteen.md for the exact three possible prime cofactors at shift 13 in the chosen residue class. Preserve the running production range while searching for a full witness or proving a global obstruction.
