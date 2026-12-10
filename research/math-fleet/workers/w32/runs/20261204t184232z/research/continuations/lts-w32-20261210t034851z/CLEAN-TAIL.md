# Deterministic clean-tail completion obstruction

Research only; this strengthens the additive multiblock result, not the unrestricted root.

Retain the full Cartesian one-point-per-type additive construction with chosen Gaussian primes g_s, product G, unit u_s and integer 1<=c_s<=H<p_min/2. Write h_s=c_s u_s G/g_s. Allow arbitrary units; strict positivity is unnecessary for disjointness: if a_t=-a_u, exact g-omission patterns imply t=u, and then a_t=0, impossible since it omits a prime.

Suppose the first block P_1 has k_1>2(b-1) slots and every later prime p satisfies

    p > 4 H^2 max(P_1).

For distinct s,t in P_1,

    h_s-h_t = [G/(g_s g_t)] [c_s u_s g_t - c_t u_t g_s].

The second bracket w is nonzero: reduction modulo g_s gives a nonzero first term. Its squared norm is <= H^2(sqrt(s)+sqrt(t))^2 <= 4 H^2 max(P_1). If p is a later prime, its conjugate Gaussian prime is coprime to the first bracket. If it divided h_s-h_t, it would divide w, forcing p<=N(w), contradiction. Therefore the k_1 values 2h_s are pairwise distinct modulo each conjugate of a later chosen prime (p is odd).

Now fix an arbitrary unordered pair of slots in every later block, i.e. a tail profile. Let z be the sum of those later components. Vary the first-block diagonal profile (s,s). For each of the at most 2(b-1) omitted later primes p, the actual vector z+2h_s is not divisible by g_p, by exact type detection. Its norm is divisible by p only if the conjugate divides the vector. The preceding injectivity shows this rules out at most one s. A union bound on the finite first block therefore leaves at least k_1-2(b-1) first slots with all later omitted primes clean. Every chosen tail profile consequently has an actual attained norm label whose rational nondivision fingerprint restricted to later blocks recovers exactly that profile. Distinct tails give distinct labels.

Thus, for EVERY permitted scalar coefficient and unit choice,

    K >= product_{j=2}^b binom(k_j+1,2),
    K/n >= (1/k_1) product_{j=2}^b (k_j+1)/2.

This counts attained labels, not possible divisors; no random cleanliness assumption and no condition on dirtiness in the first block. The proof also survives dividing all coordinates by a common Gaussian gcd (no chosen g_p divides that gcd; the original labels remain distinct under common scaling). For the divergent-mass construction, the thresholds can be chosen to ensure k_1>2(b-1) and k_2>=4k_1 while retaining 4X/q->0: each later block has mass>=1 and a starting threshold T, so k>=T/log T by monotonicity of log(p)/p for p>=T>e. Increase T_2 to satisfy both requirements. Then K/n >= 2*(3/2)^(b-2), ruling out the root scale throughout this strongly separated bounded-scalar full-product family, not just for clean-rich random choices. Weakly separated, large-coefficient, sparse non-Cartesian and different-orientation masks are outside the theorem.

## Exact tests

clean-tail.js/json generates 24 complete balanced masks with block sizes (5,2,2), (7,3,2,2), (9,2,2,2,2), arbitrary quarter-turn units and random bounded positive integer coefficients, forced parity mixture. All 24 are primitive. 23 satisfy 4X<q; one n=84 sample exceeds that strict cutoff and is retained as a separate regime. All have K=V: n=20 K=135; n=84 K=1512; n=144 K=3645. Checks: 225536 complete ordered mixed pairs; 1152 tails; 9216 first-diagonal completions, 9213 of them later-clean; 44664 exact rational norm / conjugate-prime consistency tests, 5448 one-bad-slot tests. Every tail has an attained clean completion. An initial proposed start threshold was too small for the strict separation hypothesis and was raised before the saved run. This is a deterministic theorem plus actual finite tests; no new norm-only compression. The program uses bounded scalar coefficients and unit signs; arbitrary Gaussian coefficient directions with bounded norm admit the same difference estimate if exact nondivisibility is maintained, but are not tested here.

Independent review limitation: the proof was checked separately by the author (including nonzero reduced difference and conjugate orientation), not an external reviewer. Lean interfaces staged separately pending reconciliation of the 536-declaration research checker. No root claim or filing.
