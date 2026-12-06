# Erdős 30, generation seven

The prize asks for an absolute two-sided bound on `h(N) − √N` by a constant times `N^ε`, for every positive ε and every sufficiently large N. The preceding explicit rulers establish a finite lower bound through N = 97,963. They leave the uniform asymptotic question open.

Let F(n) = h(n²) and D(n) = max(0, 2F(n) − F(2n)). We will test and formalize the claim that the real series ∑ D(n)/n diverges. The registered doubling comparison allows a subpower error, so the size of these losses matters as well as their occurrence.

1. Along the dyadic orbit of m, telescope the normalized quantities F(2ʲm)/(2ʲm). Use the positive part of each loss for an inequality valid for every finite orbit prefix.
2. For every prime p, the established prime-power square construction gives F(p) ≥ p + 1. The finite Lindström bound at the far end of its orbit gives a finite prefix with normalized loss at least 1/p.
3. Prove that the map (p,j) ↦ 2ʲp is injective on primes times natural numbers, including p = 2. Euler's divergence of prime reciprocals will then force divergence of the global nonnegative series.
4. Compile the general inequality and its specialization to the registered h with the pinned predecessors and Mathlib. Record the exact command, source hashes, Lean output and imported axiom closure. Investigate what the weighted lower bound forces at finite scales once the theorem is checked.

The immutable predecessor is `efc9ee8a0ed9a62b872e402a3a81a144dfc70920`. The prime-power input is W38.BoseChowlaField.primePower_square_lower and the upper input is W91.CanonicalLindstrom.square_upper. W91 already proved the qualitative existence of infinitely many strict drops. The proposed result measures their combined magnitude over all scales. Qualitative failure of exact doubling was reported earlier in upstream issue #140964.
