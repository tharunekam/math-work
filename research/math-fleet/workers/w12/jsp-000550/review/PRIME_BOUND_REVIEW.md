# Independent review of the all-length small-denominator certificates

This note records the primary agent's review of the w12 research results. It
does not assert the full Erdős 677 conjecture, and these prime estimates have
not been formalized in Lean in this packet.

## Published inputs and endpoints

1. J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of
   prime numbers*, Illinois J. Math. 6 (1962), 64–94, p. 71, Theorems 9, 12,
   and 13. The published statements give, for every positive real x,
   theta(x) < 1.01624 x, psi(x) < 1.03883 x, and
   psi(x) - theta(x) < 1.42620 sqrt(x). Primary paper read at
   https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf .
   DOI: https://doi.org/10.1215/ijm/1255631807 .
2. T. Trudgian, *Updating the error term in the prime number theorem*,
   Corollary 2, https://arxiv.org/pdf/1401.2689 . The interval is closed at
   its lower endpoint. The certificate correctly applies it at x=m+1,
   not x=m, and checks the extra additive unit with a strict rational margin.
   Its 2,898,242 threshold is conservative relative to 2,898,239 in the paper.
3. P. Dusart, *Explicit estimates of some functions over primes*,
   Ramanujan J. 45 (2018), 227–251, Corollary 5.5 on p. 242,
   https://doi.org/10.1007/s11139-016-9839-4 . The corollary itself has
   x < p <= x(1 + 1/(5000 log(x)^2)) for x >= 468,991,632.
   The introduction's closed-interval paraphrase is not used. Primary text
   read at https://piyanit.nl/wp-content/uploads/2020/10/art_10.1007_s11139-016-9839-4.pdf .
   The author's correction at
   https://www.unilim.fr/pages_perso/pierre.dusart/Recherche/correctif_RJ.pdf
   corrects two typographical errors in Theorem 3.5; it does not replace
   Corollary 5.5.
4. O. Ramaré and Y. Saouter, *Short effective intervals containing primes*,
   J. Number Theory 98 (2003), 10–33, Theorem 3 on p. 13,
   https://ramare-olivier.github.io/Maths/gap.pdf .
   DOI: https://doi.org/10.1016/S0022-314X(02)00029-X .
   For real x > 10,726,905,041, a prime lies in
   (x(1 - 1/28,314,000), x]. Substitution
   x=m*28,314,000/28,313,999 gives the required strict lower endpoint for
   every integer m >= 10,726,905,041. The paper also states this equivalent
   upper interval explicitly below the theorem.

## Mathematical and implementation review

The selected-term argument retains later entries not divisible by a chosen
coprime numerator p. The relation qB-pN is then nonzero for any earlier
multiple N of a transferred prime power. This remains valid when p is
composite. Counting multiples at each prime-power level gives the factorial
quotient bound; the count and the AM–GM estimate have been checked including
k=2 and the doubled-center parity convention.

The exact exponential bounds use rational Taylor sums with a geometric tail.
The finite center-ratio proof tests integer LCMs on consecutive blocks through
80,000; monotonicity fills each block, and Rosser–Schoenfeld fills the infinite
tail. No floating-point comparison decides exclusion.

The q=7 and q=8,9 C++ sieves enumerate the prime immediately after the last
allowed start. The prime-gap restriction includes all possible prime-free
later intervals. Every retained center direction determines its earlier start
exactly, with the nonnegative-start, parity, and disjointness checks enforced.
The full q=8,9 run fits its 64-bit endpoint arithmetic. The q=7 run fits the
explicit 32-bit limits of its separate implementation. Prime-power tests use
division counts, without probabilistic equality hashes.

The fixed-slope infinite-tail method was checked separately: integer W must
divide Q^2, and lies between the strict value at the cutoff and the strict
limit at infinity. The meet-in-the-middle divisor enumeration covers that
closed integer interval by disjoint prime supports and division-based product
bounds. The purely rational scale window rounds outwards and the parity filter
does not discard an admissible even-length interval. Every early surviving
scale is tested with the original arbitrary-precision interval LCMs.

## Independent executed checks

- Rebuilt the q<=6 C++ checker independently and reran its Python certificate:
  exit 0, 71,757,951 candidate pairs; maximum rounded analytic constant 23,677.
  Receipt: `q6-independent-replay.json`.
- Rebuilt the q=8,9 C++ checker independently and reran the complete Python
  certificate: exit 0, 7,189,400 candidate pairs, 486,570,087 prime gaps,
  no collision. This also reruns the rational center-ratio proof and the
  direct original-LCM prefix controls. Receipt: `q9-independent-replay.json`.

The receipts retain source hashes and the hashes of the lower-length
certificates. The all-scale lower-length calculations are computational
certificates, not an unrestricted Lean proof. See the main status for the
separate scope of the kernel-checked length-five theorem.
