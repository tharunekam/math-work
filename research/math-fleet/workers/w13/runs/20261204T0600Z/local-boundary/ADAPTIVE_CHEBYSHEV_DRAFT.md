# Adaptive logarithmic divisor caps

This extends the fixed finite-library boundary to test libraries that grow with the endpoint and may also depend on the shift. Let `D(n,k)` be an arbitrary finite set of natural numbers, and retain only its positive divisors of `n-k`. Pair those divisors with their complements. Assume every element of `D(n,k)` is at most

\[
\left\lfloor\log_{256}n\right\rfloor.
\]

Then infinitely many endpoints `n > 24` pass the paired-cardinality bound at **every** shift `0 < k < n`. No monotonicity, effectiveness, or fixed choice of the libraries is assumed.

## Exact construction and inequality direction

For an arbitrary positive integer `b`, let

\[
L_b=\operatorname{lcm}(1,\ldots,b).
\]

The pinned Mathlib theorem `Chebyshev.psi_le_const_mul_self`, together with `Chebyshev.psi_eq_log_lcmUpto`, gives

\[
\log L_b\le(\log4+4)b\le(\log256)b.
\]

The last step follows from the already proved explicit bound `Real.log_two_gt_d9`; the constant 256 is deliberately conservative. Therefore `L_b <= 256^b` and

\[
\left\lfloor\log_{256}L_b\right\rfloor\le b.
\]

This is an **upper** bound on the logarithm, which is the required direction: at endpoint `n=L_b`, each tested positive divisor lies in `[1,b]` and hence divides `n`. It consequently divides `n-k` if and only if it divides `k`. The elementary bound `2*tau(k) <= k+2` limits the size of the paired divisor set by `k+2`, at every valid shift.

Finally, `b` itself divides `L_b` and `L_b` is positive, so `L_b >= b`. Taking `b=A+25` produces a surviving endpoint greater than both `A` and 24. This proves infinitude without requiring that the sequence `L_b` be strictly increasing. No floor or ceiling error is absorbed silently.

## Scope

The statement concerns only a lower-bound method that counts an explicitly selected set of small divisors and their complementary divisors. It does not assert that the endpoint's actual divisor counts satisfy the Erdős 647 budgets. Divisors above the logarithmic cap may produce a genuine obstruction. The result does not exclude a method with a larger cap, an unrestricted adaptive divisor selection, an exact factorization argument, or a different global estimate.

The formal statement allows the library to depend on both `n` and `k`. A corollary expresses the same assumption through an arbitrary endpoint cap `B(n)` bounded by `Nat.log 256 n`. This is a larger class of methods than the earlier fixed finite library, but it remains a sharply specified class.

## Source and verification

`AdaptiveDivisorBoundary.lean` contains a standalone, byte-attributed copy of the necessary elementary definitions and counting/common-multiple lemmas from the checked `FiniteDivisorBoundary.lean` (SHA-256 `4b02201ba16696fd4f0e59c18c607a0684c754e49215a12d26fadb64c1016f87`), in an isolated `Core` namespace. It imports the pinned Mathlib Chebyshev and explicit logarithm bounds. The copy avoids depending on optional serialization of a reusable local module; the new exact source is compiled as one unit. The adaptive file's own receipt, when present with exit code zero, is the verification record; this note alone makes no compilation claim.

All results are internal research lemmas. They do not solve or refute the full canonical Erdős 647 question and are not presented as a complete upstream proof.
