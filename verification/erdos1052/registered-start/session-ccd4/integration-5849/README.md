# Registered 5849 specialization: proved

The [full replay](https://github.com/tharunekam/math-work/actions/runs/48458852044/job/148853804360) passed at [9510f08f](https://github.com/tharunekam/math-work/commit/9510f08f84c57d3ff9df4397a5e90b760645e1be). The unchanged runner checks the parent and the single substitution `w := 5849`. The runner strictly compiled all 305 sources in order. [check-tail.py](check-tail.py) rehashed all objects and independently replayed the final twelve modules. The ZIP was downloaded and rehashed separately: all 305 sources match the local rebuild; all 308 named axiom reports match the raw logs. `WitegRegistered5849.registered_case` uses exactly `propext`, `Classical.choice` and `Quot.sound`. This case cannot establish the full registered numeric H3.

[Accepted marker](accepted/accepted.json) · [Archive validation](accepted/validation.json) · [Kernel commands](accepted/commands.json) · [Complete hosted ZIP](accepted/replay.zip) · [Job log](accepted/job.log)

### Why the row rules out the base

Write a = v₂(n), f = v₅₈₄₉(n), g = v_z(n). Under the registered hypotheses the only repeated odd primes are 5849 and z. The lower bounds are a ≥ 128, f ≥ 32 and g ≥ 2. In particular f is positive and divisible by 32. The primes 3, 5, 7, 19, 31, 223 and 607 all occur to the first power. Write Q for the increasing list of the other ordinary odd prime factors. The unitary divisor equation, divided by the seven forced contributions, gives

$
(1+2^{-a})(1+5849^{-f})(1+z^{-g})\prod_{p\in Q}(1+1/p)
= 2\prod_{q\in\{3,5,7,19,31,223,607\}}\frac{q}{q+1}
= \frac{4196191}{4194304}.
$

The balance adapter uses integer products to avoid division. The initial-state adapter removes all factors of 2, 5849 and z from each successor p+1. The product of the residuals divides 31·223·607 times the product of Q. Every member of Q is at least 2100, and each candidate passes the restriction excluding 3, 5, 7 and 19 from its successor. This supplies the finite search's initial state at lower bound 2048 with unused tags [31, 223, 607] and accumulated ratio 1.

At the first interval, 4095, 2427 and 3567 have divisor 3. The surviving candidate is 3967: its successor is 128·31. Taking it consumes the tag 31 and multiplies the ratio by 3968/3967. Skipping it leaves the ratio 1. These are the two encoded children at lower bound 4096.

A lower leaf has already reached the target before multiplying by a factor strictly greater than 1. An upper leaf remains strictly below the target even after the allowance for the remaining primes and the repeated factors. At a branch, the covering argument passes any possible realization to a listed child. The hidden-mass argument controls the omitted terminal factors, including those beyond the finite exponent box. Once all leaves are excluded, the starting state cannot be realized. The final implication therefore follows by contradiction; the proof does not turn the zero mask bit into a one.

The [prior tree comparison](prior-tree-join.json) binds the exact ordered tree to the independently generated 922-row archive. The [live-state run](https://github.com/tharunekam/math-work/actions/runs/48458851905) is a separate check of the 33 standalone files.

### Reproduce the arithmetic checks

Run at the root of an exact Git checkout with Python 3.12. The output directory must be fresh.

```sh
here=verification/erdos1052/registered-start/session-ccd4
audit="$here/integration-5849"
python3 "$here/derive-5849.py" --candidate . --expected-commit "$(git rev-parse HEAD)" --out /tmp/derived-5849
python3 "$audit/verify-row.py" /tmp/derived-5849/registered-5849-sources.tar.gz
python3 "$audit/verify-floors.py" /tmp/derived-5849
python3 "$audit/verify-terminals.py" /tmp/derived-5849
python3 "$audit/accepted/verify-integrated.py" "$audit/accepted/artifact.json" "$audit/accepted/replay.zip" /tmp/derived-5849 /tmp/checked-5849
python3 "$audit/authenticate.py" --candidate . --archives "$audit/archives" --out /tmp/authenticated-5849.json
```

1. [Row result](row-audit.json): the rank of 5849 among primes at least 2626 congruent to 1 modulo 4 is 188 when counting from zero. Its mask bit is zero. The only possible positive parameters s satisfying 2^(s+1) | 5848 are 1 and 2. The row arithmetic was recomputed over exact fractions, including all 22 dyadic prices and jump thresholds. All 130 states are reachable from the root by the 129 encoded edges: 51 expand, 8 close by the lower test and 71 by the upper test.
2. [Coverage result](floor-audit.json): exact enumeration reproduces 7,099 candidates in 732 intervals, including 6,566 proper-divisor witnesses and 533 occurrences of 51 distinct primes verified by trial division. All 2,665 Fermat checks on the retained occurrences also pass. It recomputes 611 tag bounds across all 122 blocks and the full 51 first-interval choice lists. Two out of 131 subsets are rejected by divisibility of the cost. All 129 retained children agree with the encoded lists.
3. [Terminal witnesses](terminal-primes.json): of the 600 values 2^k · 5849^i − 1 for k = 1,…,100 and i = 0,…,5, 11 are outside the admissible range, 576 have proper divisors and 13 are listed. For each listed N, the script checks exact order N+1 of x modulo each prime divisor r of N using x² − P x + 1. Frobenius fixes or swaps its two distinct reciprocal roots, so the order divides r−1 or r+1. Thus N ≤ r and r=N. The abstract arithmetic checks and these independent numerical certificates are not a Lean verdict.

### Evidence

The [three original ZIPs](archives/) include the two stock-accepted terminal proofs, the 13-module balance check and the 16-module initial-state check. [GitHub metadata](archive-bindings.json) binds their exact digests; [the independent manifest](authentication.json) covers individual members. The submission itself is [upstream #243045](https://github.com/lefttosolve2/open-math-agents/pull/243045). These two terminal proofs are separate from H3.

The frozen packet and specialization preserve the work of 5911, 5f75, b0c4, d425, 53e6 and the Witeg arithmetic and forest contributors. Only the Start and Balance copies differ from the 305 frozen inputs. [Source preflight](source-preflight.json) · [Bridge evidence](registered-bridge.json).
