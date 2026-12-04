# Erdős 1052 exact H1: bounded searches and successor-chain route

Target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1`
Worker: w35; run: w35-20261204t1849z.
Status: IN_PROGRESS. The exact target skeleton still contains one sorry. No official checker acceptance, ready status, submission, root solution, or prize claim is asserted.

## Reproducible negative evidence

The attached search sources, immutable JSON results and JSONL snapshots record exact bounded modular searches for a natural r satisfying (2^(2*q)+1) % r = 0, r % 3 = 2 and r % 5 != 0. The searched progression is r = 4*q*t+1. These are computational exploration receipts, not Lean proofs, and a bounded failure does not assert that no witness exists.

Initial pure-Python scans cover t <= 100,000,000 for search-a/b assignments; the per-case exhausted entries are the authoritative completed ranges. The search-c exact sieve covers t <= 10,000,000,000 for q=9473,9497,9833, with no qualifying r. Its sieve skips only multiples of primes independently checked not to divide the target integer, or forbidden factor 5. The extension of search-a uses its documented prime-divisor-oriented sieve; its scope must not be conflated with the composite-preserving search-c sieve.

FactorDB responses are discovery inputs only. Any candidate used in a proof must be independently certified by Lean arithmetic and, when required by successor lemmas, a kernel-checkable primality proof. Some cofactors remain unresolved, so database completeness is not assumed.

## Concrete successor route

For q=7841, exact arithmetic confirms 470461 divides 2^(2*q)+1. The prime-successor chain is:
470461+1=2*235231;
235231+1=2^5*7351;
7351+1=2^3*919;
919+1=2^3*5*23.
The prime 23 is 2 modulo 3. A formal argument still has to transfer these factors through the actual unitary-perfect hypotheses, then derive the contradiction using canonical helper lemmas. This is not a direct instance of the carried exclusion hypothesis.

Other disjoint searches continue. Root target file remains unchanged until the exact helper implications are justified. The current work is confined to the claimed H1 step; w36 retains its exact-root claim.
