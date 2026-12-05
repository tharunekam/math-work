# Exact collision classification and prime-summand uniqueness

The pinned Lean 4.33.1 kernel checked the unrestricted classification of every equality F_s + F_t² = F_b + F_u² for s,t,b,u ≥ 2. Each distinct pair can be oriented with t>u, in which case s<b. For t≥6 the only possibilities are (s,b,u)=(2t−1,2t,t−2) and (2t−3,2t−1,t−2). There are exactly nine unrestricted edges at t≤5. Requiring at least one odd Fibonacci number at each endpoint leaves six boundary shifts, 9,14,17,22,30,59. The first infinite family always satisfies the endpoint requirement and has even shift precisely when t=1 mod 3. The second survives exactly when t=1 mod 3, and then its shift is even. The surviving edges form a matching. The source gives a computable function recovering each vertex’s unique possible partner.

In particular at most two admissible ordered pairs occur for any fixed prime and fixed n globally. On either of the following progressions each fixed odd prime can occur at most once:

* n = 4217622774 (mod 5193801690).
* n = 62072857311 (mod 78265218570).

For the progressions, every non-diagonal equal pair belongs to one of the classified families. At each possible shift the separate finite modular sieves find a nontrivial proper divisor of the residual p. A prime p>2 cannot have such a divisor. Equality of the second indices forces equality of the first because the Fibonacci sequence is strictly increasing from index 2. This establishes injectivity, irrespective of the size of n or the four indices. It does not establish the existence of a prime representation at a given n.

The public Mathlib statements are NatFibCollision.oriented_exact, admissible_exact, boundary_shifts, large_a_even, large_b_even, fixed_prime_at_most_two and NatFibProgressions.unique (all in namespace A154258). The latter directly uses Nat.Prime, Odd and Nat.fib. The corresponding pure-kernel progressions theorem is CollisionProgressions.both_progressions.

Run `bash check-progressions.sh /absolute/path/to/research/math-fleet/workers/w47/runs/a154258` for the 14 pure modules. Running the same script under the pinned `lake env` with the final argument `mathlib` checks all 16 modules, starting with a fresh temporary build directory. The dependency pins are google-deepmind/formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The native receipt records actual source hashes, commands, exit statuses and complete Lean stdout.
