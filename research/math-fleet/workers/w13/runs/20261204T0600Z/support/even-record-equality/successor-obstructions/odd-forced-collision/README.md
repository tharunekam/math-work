# Forced collisions at four additional successor shifts

Isolated W13 support. Principal W13 STATE and registered W49 generation 4 unchanged; no root acceptance. Let W=360360, L=720720, P the 75 primes p>13 with p-1 dividing L, P_large={p in P:p>24}. Under the previous odd prime-power hypotheses (ell>180181 prime, ell=1 mod L, r=B^(ell-1), B odd, T=tau(r)=ell^d, n=r+T-2, W|n), the two possible residues n modulo p are x-1 if p is absent and x-2 if present, where x=T mod p. The prior individual paired tests force a prime absent if its present shift lies in S, and force present if its absent shift lies in S; double failure excludes immediately. S={1,2,3,4,5,6,8,9,10,12,18,20,24}. M counts forced-present primes, A14 and A16 count x=15 and x=17 modulo p, respectively; prior exact projection M+max(0,A14-1)+max(0,A16-1)<=d.

## Uniform actual obstruction

At j=7,11,13,21 the wheel divisor is j. Its divisor count is respectively 2,2,2,4. One auxiliary prime alone is within the paired budget (4*tau(j)<=j+2); two distinct primes p,p'>24 yield 8*tau(j)>j+2. Indeed j*p*p' divides n-j, and if n-j>(j*p*p')^2 the divisors and complements are disjoint. The size condition holds uniformly under the above ell bound and r>=3^(ell-1); T>j+2 ensures r<n-j<n. Thus any collision of two such primes gives an actual successor violation, not just a modular failure. If r is a strict record, the next strict record is at or before n-j.

For each p>24 the following cases have forced hits:
- shift 7: x=8 (present would hit forbidden shift 6), x=9 (absent would hit forbidden shift 8);
- shift 11: x=12 (present would hit 10), x=13 (absent would hit 12);
- shift 13: x=14 (present would hit 12);
- shift 21: x=22 (present would hit 20).

Let C7,C11,C13,C21 count the indicated classes among P_large, and let A14_large count x=15 among P_large. A prime with x=15 hits shift 14 when absent and shift 13 when present. At most one of ALL A14 primes can be absent, so at least max(0,A14_large-1) large ones must be present. Therefore necessary conditions, in addition to the preceding support inequality, are

C7<=1, C11<=1, C21<=1, C13+max(0,A14_large-1)<=1.

These four conditions do not require a bound on omega(B). For example if T=8 modulo both 31 and 37 and both prime-minus-one values divide E in r=B^E, then for each p either n=6 or n=7 modulo p. A shift-6 hit excludes immediately; otherwise both hit shift 7. This holds for arbitrary T, E with the stated size and successor conditions, not only prime-power T. For d=1, ell=1 mod L and ell=8 mod 31*37 is a reduced CRT progression, hence infinitely many prime parameters by Dirichlet. This is a genuine unconditional infinite all-base exclusion independent of d's support count.

## Exact local limit

The prior individual Wp sieves and full joint shifts 14,16, together with paired tests restricted to P_large at shifts 7,11,13,21, are feasible if and only if there is no double failure, the prior support inequality holds, and the four new conditions hold. Necessity proved above. For sufficiency choose every mandatory-in prime. For A14 choose all but one, with the absent prime in P_large if possible; for A16 choose all but one. These choices minimize both the support count and the number of large primes hitting shift 13. Choose every other nonmandatory prime absent. For the new shifts, the only possible residues for present hits are x=9,13,15,23, and absent hits x=8,12,14,22, respectively; x=23 is free and is chosen absent. For the old shifts 14,16 the optional present-hit states x=16,18 are absent. The small primes 17,19,23 are tested in the previous constraints; the added four joint tests explicitly exclude them. Their A14/A16 states satisfy the previous checks, as in the prior proof. Thus each targeted shift has at most one permitted auxiliary prime factor, and the specified paired counts fit. Fill the unused degree budget with fresh odd primes outside W and P, taking squarefree B with exactly d primes. Wheel equality holds, tau(r)=ell^d, and all the stated paired tests pass. CRT/Dirichlet realize every counted reduced parameter class infinitely often. This is only exact for these tests; it is NOT an actual Good endpoint, actual record, or the whole joint all-shift sieve.

## Independent exact enumeration

Python: cyclic-group image multiplicity gcd(d,p-1); only exceptional residue images need testing, then a compact cost/bitmask recurrence processing large primes first to optimize the choice of the one absent A14 prime. JavaScript: directly enumerates all nonzero parameter residues and tracks the eight counts M,A14_large,A14_small,A16,C7,C11,C13,C21, rejecting monotone necessary inequalities. Both use exact integers. The prior totals agree with archived odd-joint-two-shifts counts for every d=1..8. The new exclusions among prior survivors are respectively 32.1225432%, 29.3735137%, 44.6118186%, 38.3389649%, 33.5905400%, 47.9010173%, 36.6162713%, 45.0229442%. Full exact counts in counts.json. Degree one total exclusion grows to 99.9074854%.

Concrete seed ell=1081686125521 certified prime by exhaustive trial division through 1040041, with ell=1 mod L, ell=8 mod 31 and 37 (also 43). Earlier tests require exactly prime 23 in B and A14={17}, A16 empty. B=23 gives exact wheel equality and passes all prior specified individual and 14/16 joint tests. Every compatible B fails at shift 6 or 7 by the two-prime argument; B=23 has all three factors 31,37,43 at shift 7. No claim that r was a strict record. This is an explicit strict strengthening far outside the scanned interval.

## Verification limits

Ordinary proofs and independent exact arithmetic only. Lean module contains the copied pairing helper and new forced-pair bridge with concrete residue alternatives as hypotheses; no claim of formalized full Fermat/CRT/Dirichlet step, census, or kernel acceptance. Local lake absent (exit 127); direct upstream git DNS failure. Archived pins not independently refreshed. Earlier push CI absent and owner-scoped CI request required. Remaining: genuine nonlocal coverage, arbitrary attaining indices and compiling accumulated drafts. No root submission or release.
