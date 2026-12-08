# Weighted lower bound on the distinct primes needed to obstruct every offset

Session `sess-20261208-2234-4020`. For the two primitive input classes 3 and 7 modulo 8, a failure of every candidate below requires **at least twenty-seven different primes congruent to 3 modulo 4** to appear with odd valuation among the candidate residuals. Each such prime is coprime to the input. Together with the unweighted bound of at least 37 in the other four primitive input classes, the common lower bound is 27 for every putative primitive counterexample n>2²⁰.

Choose restricted offsets S=α·9ᵇ+β·25ᵈ≤2²⁰ with α,β in {1,4,16,64} and exponents b,d≥0. Use only those distinct numerical offsets giving n−S modulo 8 in {1,2,5}. If n exceeds the largest selected offset, all these residuals are positive and their odd parts are 1 modulo 4. When a residual fails the two-square criterion, at least one prime 3 modulo 4 occurs in it to an odd power. The number of such primes is even by the odd-part congruence, hence at least two. A prime p of this type dividing n cannot divide a residual: then p divides S, a sum of two squares, forcing both coordinates divisible by p. The second restricted root has only 2 and 5 as possible prime factors.

Assign each selected offset its listed nonnegative integer weight. The total weighted number of incidences between failed offsets and their odd-valuation primes is at least twice the total weight. For each inert p let C(p) be the largest possible total weight of offsets with odd valuation for a single input, maximizing over the residue of that input at p. The sum of the largest 26 values of C(p), allowing the maximizing input to differ from prime to prime, is an upper bound for what any 26 primes can cover at the given input.

| Input modulo 8 | Offsets examined | Offsets of positive weight | Largest examined offset | Total weight | Required incidences | Largest 26 capacities |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 140 | 105 | 1,006,561 | 146 | 292 | 268 |
| 7 | 92 | 80 | 922,066 | 733 | 1,466 | 1,465 |

## Why the exact verifier is finite

For primes exceeding the offset span two distinct offsets cannot agree modulo p, so C(p) equals the greatest single weight. The verifier treats every prime up to the span by an Eratosthenes sieve. Offsets hit by one prime all belong to a single residue class modulo p. Inside such a class, if some second base-p digit is missing, choose this digit for the input so every offset in the class has valuation one.

For any remaining class, take any input n and choose an offset s with the largest number e of matching low base-p digits. If pᵉ is at most the span and e finite, some value s+u·pᵉ with 1≤u<p matches n through the first differing digit. This representative gives exactly the same odd-valuation hits throughout the class. When pᵉ exceeds the span, s is isolated and its own valuation can be chosen odd; all other offsets have already acquired their final valuations. Testing two consecutive exponents beyond the span covers both parities. A probe that equals some offset assigns zero contribution at that position, which can also be realized by a sufficiently long even valuation. These observations justify the integer computations in the verifier for all possible larger inputs.

## Reproduce the certificates

The checked inputs are `weights.json` (class 7) and `weights3.json` (class 3). The verifier regenerates offsets from the allowed square factors, checks all weights, checks every relevant prime and computes the strict inequalities above. It uses Python's standard library. The optional search script uses SciPy HiGHS to select weights and does not participate in verification.

    python3 verify.py
    python3 verify.py --r3

Outputs are `result.json` and `result3.json`, including the ordered top capacities and SHA-256 of each certificate. To reproduce the weight search, use `python3 optimize.py` and `python3 optimize.py --r3`. This argument is a necessary obstruction condition. It does not show that the listed residuals always contain a two-square norm.
