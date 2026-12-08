# Weighted Fibonacci wheel obstruction (generation 21, 2026-12-08)

**Scope.** This is a new written, exact-certificate-assisted strengthening of the existing local-admissibility approach; not a Lean proof, a full Hou–Zeng proof, or a counterexample. The Catalan support inputs are the prior written results SINGLE-COORDINATE.md and TWO-ODD-COORDINATES.md (the latter independently reviewed), in the parent directory; they are not asserted to have been formalized. See also MINIMUM-WHEEL-PRIMES.md (previous thresholds 14 and 18) and generation20-local-admissibility/README.md.

For an even positive modulus M and residue R define A(M,R) as the set of positive Catalan indices t for which some allowed Fibonacci index s >= 2 satisfies gcd(R-F_s-C_t,M)=1. If R is odd and M has at most 18 distinct odd prime factors, or R is even and M has at most 27 distinct odd prime factors, A(M,R) is infinite. Consequently finite A requires at least 19 or 28 distinct odd prime factors, respectively. This strengthens the exclusion of an empty A and does not address universal positivity.

## Argument

Let P_p be the least positive return period of the pair (F_i,F_{i+1}) modulo an odd prime p. The recurrence is invertible, so its orbit is a cycle with distinct pair states. Cassini gives F_{i+1}^2-F_i F_{i+1}-F_i^2=(-1)^i; hence P_p is even and for a fixed value F_i=a and fixed parity of i there are at most two indices in a period, by the quadratic equation in F_{i+1} over the field.

Use m=2520 and nonnegative integer weights w_r (zero except on residues r mod m with F_r of parity opposite R, i.e. r divisible by 3 for R odd and not divisible by 3 for R even). W=sum w_r>0. Choose an index modulo the lcm of m and all relevant prime periods with distribution proportional to w_{s mod m}. Marginally for d=gcd(P_p,m), H_d(j)=sum_{r congruent j mod d} w_r, the chance of F_s=a mod p is exactly

    d/(P_p W) * sum_{0<=i<P_p, F_i=a} H_d(i mod d).

Indeed each compatible pair of residues mod m and P_p has equal multiplicity in the common period. Take the maximum U_p over a. All primes with P_p<=180 divide gcd(F_d,F_{d+1}-1) for at least one 1<=d<=180, and conversely any prime dividing one such gcd has a return by time 180. The exact verifier certifies the complete odd-prime inventory (123 primes) by recursive Lucas order certificates, integer gcd and exhaustive division, then enumerates the cycles. No external factorization or LP oracle is used by the verifier.

For an unlisted odd prime, P>180, d=gcd(P,m) is an even divisor of m. Let L_d be the smallest multiple of d greater than 180 with gcd(L_d,m)=d. By the two-state bound for each parity and P>=L_d,

    U_p <= 2d*(max_{j even} H_d(j)+max_{j odd} H_d(j))/(L_d W).

Maximize this over the even divisors to get a single valid tail bound B for every unlisted prime, independent of its size. Thus the expected number of odd-prime hits p|R-F_s for any k distinct odd primes is at most the sum of the k largest entries of the list of all 123 U_p and k copies of B. The latter artificial copies are conservative; no claim about attainable joint residues is needed.

The integer-weight certificate and exact verifier give:

| R parity | k | W | B | upper bound on expected hits |
| --- | ---: | ---: | --- | --- |
| odd | 18 | 99928 | 38069/399712 | 85652041/28579408 < 3 |
| even | 27 | 100114 | 5743/100114 | 1956599947/660595078 < 3 |

There must be an index with at most two hits, since a nonnegative integer-valued random variable with expectation <3 cannot be >=3 everywhere. Translate this index by a multiple of the common period to meet the registered positive index condition. Its Fibonacci value has opposite parity to R. The prior zero-, one-, and two-odd-prime Catalan support constructions supply arbitrarily large even Catalans that are units at the hit primes and zero modulo all other odd prime factors of M. Therefore R-F_s-C_t is odd and nonzero modulo each odd prime factor of M, so is coprime to M, including any prime powers. Arbitrarily large such t prove infinite A. If there are fewer than k odd primes, the same bound applies (the remaining nonnegative terms can only increase it). The generation 20 density theorem then supplies positive relative proportion with diverging distinct-prime multiplicity in these fixed progressions; this does not rule out exceptional individual n.

## Reproduction

Use ordinary Python 3 (not python -O, since the verifier uses assertions). Decode the byte-exact compact certificate and run:

    python -c "import base64,gzip,pathlib; pathlib.Path('certificate.json').write_bytes(gzip.decompress(base64.b64decode(pathlib.Path('certificate.json.gz.b64').read_bytes())))"
    python verify.py
    python crosscheck.py

Raw certificate SHA-256: a8d5086444de7f33ac029214dbbb663761ab7e3d6db7ac28ff54657526b6ab13. The certificate has 148 recursively certified primes including auxiliary factors. Crosscheck sums weights over the full joint period rather than using projected H_d counts for listed primes; its direct period scan for the tail is complete since each even d|m occurs as gcd(P,m) within a window of length m by periodicity (all P beyond the first such P reduce the bound). Both local programs returned the same exact bounds. No independent human or Lean validation claimed.

Weights were discovered with floating-point LP and rounded; broad candidate sweeps reached their time limits. The discovery inventory used the period-120 prime list while using a proposed tail cutoff of 180; **that discovery LP alone was not a certificate**. The separate exact verification explicitly includes all 123 period-at-most-180 odd primes and proves the displayed strict bounds for the rounded weights. The search is not an optimality claim, and the incomplete broad sweeps should not be repeated as if they were verification failures.

Next: optimize the wheel certificate with the full verified inventory; explore a structurally stronger obstruction or a complete counterexample, rather than interpreting finite-prime bounds as a solution of the registered theorem.
