# Independent mathematical review: missing odd prime

## Verdict

**Pass for the mathematical statements, complete ordinary arguments, and exact original-type guard.** This review does not claim Lean elaboration or kernel verification. The compiler and transitive-axiom check remain separate gates.

The reviewed source is `MissingOddPrime.lean`, SHA256 `f637f16ae16510fc1335eb55c958a6e0c0bc40c86940adeceeccd97e08c83512`, Git blob `a539a2ea4c2ce9d32bfc05934cc7f0c09898a7af`, 6,226 bytes. The reviewed guard is `MissingOddPrimeGuard.lean`, SHA256 `605bd1ec50263ebb579f1a6866cb128e01690dc0caa3e9840e73e30977ea7c38`, Git blob `2ed2dc5a8d25d3976956c0af8426615505a3bd0d`, 712 bytes. This verdict is bound to those exact bytes.

The reviewer did not author or edit these Lean files. All three public theorems and both supporting private arguments were read. No finite enumeration is being substituted for the universal reasoning below.

## 1. The sum of odd primes exceeds the index

The definition `oddPrimesUpTo n` is exactly the primes at most `n`, excluding 2. The theorem asserts that their sum exceeds `n` for every natural `n >= 5`.

For `n = 5,6`, the sum includes 3 and 5 and equals 8. For `n = 7,8,9`, it includes 3, 5 and 7 and equals 15. These establish all five base cases.

For `n >= 10`, put `m = floor(n/2)`. Then `5 <= m < n` and `2m <= n <= 2m+1`. Strong induction gives `S(m) > m`. Bertrand gives a prime `p` with `m < p <= 2m`; thus `p` is odd, is not already counted in `S(m)`, and is at most `n`. Consequently

\[
S(n)\ge S(m)+p\ge (m+1)+(m+1)=2m+2>n.
\]

The source establishes the required set inclusion and nonmembership before adding the sums. There is no circular induction or unproved assumption about a prime gap beyond the standard Bertrand theorem.

## 2. The sum of distinct prime divisors is bounded by a positive number

For any finite set of integers at least 2, its sum is at most its product. The empty case is `0 <= 1`, and the singleton case is equality. In a nonempty induction step, the previous sum `s` satisfies `s >= 2`; for the new element `a >= 2`, one has `a <= 2(a-1) <= (a-1)s`, so `a+s <= as`. The previous sum-to-product inequality then completes the induction.

If the finite set consists of distinct primes dividing a positive natural `a`, their product divides `a`. The source proves this by induction: a newly inserted prime is coprime to each existing distinct prime and hence to their product, so divisibility of the two coprime factors combines into divisibility of their product. Positivity of `a` then gives that product at most `a`.

Combining the two inequalities proves `sum_distinct_prime_divisors_le`. Its hypotheses permit an arbitrary finite subset of the prime divisors; the set need not contain all of them. Positivity of `a` is essential and is retained in the guard.

## 3. A prime missing every positive part

The final theorem ranges over an arbitrary finite index set `s` and a function `a : ι -> Nat`. It assumes every selected value is positive and the total `n = sum_{i in s} a_i` is at least 5. It concludes the existence of an odd prime `p <= n` dividing none of the selected values. Equal part values at different indices are allowed.

Suppose instead every odd prime at most `n` divides at least one part. For each such prime, its value is at most its total contribution across all divisible parts. Summing and interchanging the two finite sums gives

\[
\sum_{p\in P}p
\le \sum_{i\in s}\sum_{\substack{p\in P\\p\mid a_i}}p
\le \sum_{i\in s}a_i=n.
\]

The second inequality is precisely the distinct-prime-divisor theorem for each positive part. Double counting a prime that divides several parts only enlarges the middle expression and therefore causes no problem. The resulting bound contradicts Section 1.

The source carries this argument without choosing an injective assignment of primes to parts. Such an assignment would be unnecessary and generally unavailable. The missing prime may depend on the entire family; the theorem does not claim a uniform prime working for all partitions at a fixed index.

Both principal restrictions matter. At total 4, the parts 1 and 3 have no missing odd prime at most 4. Allowing a zero part would also fail, because every prime divides zero. The source and guard retain total at least 5 and positivity of every selected part.

## Exact guard and scope

The guard has three statements, matching all three public theorems. Its first statement expands the prime set directly as the range/filter expression, rather than trusting a differently interpreted abbreviation. The final statement preserves all index-family quantifiers, positivity and total hypotheses, the prime and oddness conditions, the upper bound, and the assertion that the prime divides none of the parts.

This is the missing-prime combinatorial component of the prior ordinary integrality argument. It does not construct the cyclotomic expansion, establish the partition coefficient identities, apply the weighted-divisor helper, handle the boundary indices, or prove nonnegativity. Combined mathematical usefulness does not replace those remaining formal integration obligations.

The source contains no new axiom, admitted proof, executable metaprogram or changed mathematical assumption. Exact pinned Lean API resolution, tactic execution and transitive axioms still require actual compilation. No compiler or remote mutation was performed for this review.
