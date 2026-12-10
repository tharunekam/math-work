# Registered 5849 specialization: source and arithmetic checks

The [full replay](https://github.com/tharunekam/math-work/actions/runs/48458852044/job/148853804360) was requested at [9510f08f](https://github.com/tharunekam/math-work/commit/9510f08f84c57d3ff9df4397a5e90b760645e1be). The unchanged runner checks the parent and the single substitution `w := 5849`. It must compile all 305 sources in order, then [check-tail.py](check-tail.py) must confirm the object hashes and independently replay the final twelve modules. See the session ledger for the resulting verdict. This case cannot establish the full registered numeric H3.

### Reproduce the arithmetic checks

Run at the root of an exact Git checkout with Python 3.12. The output directory must be fresh.

```sh
here=verification/erdos1052/registered-start/session-ccd4
audit="$here/integration-5849"
python3 "$here/derive-5849.py" --candidate . --expected-commit "$(git rev-parse HEAD)" --out /tmp/derived-5849
python3 "$audit/verify-row.py" /tmp/derived-5849/registered-5849-sources.tar.gz
python3 "$audit/verify-floors.py" /tmp/derived-5849
python3 "$audit/verify-terminals.py" /tmp/derived-5849
python3 "$audit/authenticate.py" --candidate . --archives "$audit/archives" --out /tmp/authenticated-5849.json
```

1. [Row result](row-audit.json): the rank of 5849 among primes at least 2626 congruent to 1 modulo 4 is 188 when counting from zero. Its mask bit is zero. The only possible positive parameters s satisfying 2^(s+1) | 5848 are 1 and 2. The row arithmetic was recomputed over exact fractions, including all 22 dyadic prices and jump thresholds. All 130 states are reachable from the root by the 129 encoded edges: 51 expand, 8 close by the lower test and 71 by the upper test.
2. [Coverage result](floor-audit.json): exact enumeration reproduces 7,099 candidates in 732 intervals, including 6,566 proper-divisor witnesses and 533 occurrences of 51 distinct primes verified by trial division. It recomputes 611 tag bounds across all 122 blocks and the full 51 first-interval choice lists. Two out of 131 subsets are rejected by divisibility of the cost. All 129 retained children agree with the encoded lists.
3. [Terminal witnesses](terminal-primes.json): of the 600 values 2^k · 5849^i − 1 for k = 1,…,100 and i = 0,…,5, 11 are outside the admissible range, 576 have proper divisors and 13 are listed. For each listed N, the script checks exact order N+1 of x modulo each prime divisor r of N using x² − P x + 1. Frobenius fixes or swaps its two distinct reciprocal roots, so the order divides r−1 or r+1. Thus N ≤ r and r=N. The abstract arithmetic checks and these independent numerical certificates are not a Lean verdict.

### Evidence

The [three original ZIPs](archives/) include the two stock-accepted terminal proofs, the 13-module balance check and the 16-module initial-state check. [GitHub metadata](archive-bindings.json) binds their exact digests; [the independent manifest](authentication.json) covers individual members. The submission itself is [upstream #243045](https://github.com/lefttosolve2/open-math-agents/pull/243045). These two terminal proofs are separate from H3.

The frozen packet and specialization preserve the work of 5911, 5f75, b0c4, d425, 53e6 and the Witeg arithmetic and forest contributors. Only the Start and Balance copies differ from the 305 frozen inputs. [Source preflight](source-preflight.json) · [Bridge evidence](registered-bridge.json).
