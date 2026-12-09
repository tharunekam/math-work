# Exact CRT enumeration experiments

The primary checker at commit 3d04a86dd2f85f72b5f7210dce853ab46c22a25c uses the validated bulk division by the known CRT modulus. These two experimental sources preserve the original prefix enumeration and exact residual assessment.

## Integer projection

The projected implementation uses an integer scale Q and M₀ = floor(M/Q). Each CRT coordinate eᵢ has eᵢ = Q qᵢ + rᵢ with 0 ≤ rᵢ < Q. The two projected half sums are reduced modulo M₀. If their unreduced sum is A and the total count of projected modulus subtractions is K, then Q A differs from the corresponding exact coordinate sum minus K M by δ = K(M − Q M₀) − Σrᵢ. With k coordinates, |δ| ≤ kQ.

Every exact residue m in the tested interval therefore lies within kQ of one of the lifted projected windows. The fast path requires M > U + 4kQ and uses lifts −1, 0, 1 and 2. Projected values stay below 2⁴⁹ and are exact JavaScript integers. Every candidate is reconstructed with BigInt arithmetic and checked against the original bounds.

The validation includes five complete small searches, four large baseline comparisons, four comparisons of the typed-array implementation, and 120 direct multiset comparisons over 83,312 independently enumerated subset values. The direct cases include 24 boundary constructions with coordinates close to zero and the modulus.

The measured typed-array implementation took 2.348 seconds against 2.162 seconds for the baseline on the first thousand index34 classes at threshold1000. The corresponding threshold10000 comparison was 3.827 against 3.284 seconds. This implementation remains an experiment.

## Euclidean inversion

The second variant replaces the prime-residue inverse scan with exact BigInt extended Euclid and validates every returned inverse. Four complete small searches and three large ranges agreed in every output field and ordering. The large measurements ranged from a slight improvement of 1.407 to 1.395 seconds to a regression of 1.659 to 1.703 seconds. The baseline inverse scan is retained.

Both sources can be replayed with the same arguments as least-prime-crt.cjs. The validation JSON retains the actual measurements. Native Lean acceptance remains pending.
