# Generation 34: charge and refund zero-residue coordinates

## Result and scope

Every progression R modulo an even M with at most 12 odd prime divisors p of M for which R is nonzero mod p (odd R), or at most 18 such primes (even R), contains infinitely many represented targets. Arbitrarily many zero-residue prime factors and arbitrary prime powers are allowed. This strengthens generation 33's 11/15 cutoffs and closes its odd-12/even-16 gaps. This is fixed-progression local admissibility, NOT universal positivity, nor a counterexample.

## Charged multiplier lemma

Use generation 33's notation: S is the set of nonzero-residue odd coordinates, H a finite anchor set of short-period primes, D=S intersect H, and T=lcm(6,P_p: odd p|M) with P_p the Fibonacci pair period. Choose a positive multiplier m according to integer weights w_m/W, and choose a unit u uniformly modulo T. Let s=m u (choose a positive representative and increase by T if needed to ensure s>=2). Require 3|m exactly for odd R. Then F_s has parity opposite R. Write A_m for the set of odd prime divisors of F_m. The zero-rank identity z_p|s iff p|F_s, with z_p|P_p, gives p|F_s iff p|F_m for each odd p|M. Unlike generation 33, do NOT require A_m to be contained in D.

The number of hits on zero-residue odd coordinates for this multiplier is at most |A_m outside S|. Define C=E|A_m outside D|. This initially charges every possible zero hit, even if the prime is not a divisor of M. For any short-period p in S outside H, refund Z_p=Pr(p belongs to A_m). The true expected zero-hit count is at most C minus the sum of these refunds; omitted refunds for other primes can only increase the bound.

Let V_p be the maximum over nonzero a mod p of Pr(F_s=a mod p), obtained by exact unit enumeration modulo P_p. This is valid because reduction from units modulo T onto units modulo P_p is uniform. For p in D use V_p; for short p outside H use the signed value V_p-Z_p. (It can be negative.) Let B be a common upper bound for V_p for all longer-period primes. We may ignore their refunds. For |S|<=k the total expected number of odd hits is thus bounded by

    C + sum_{p in D} V_p
      + sum of the largest k-|D| values of
        {V_p-Z_p : p short, p not in H} union {k copies of B, k copies of 0}.

The zero padding is essential because |S| may be smaller than k and some signed values are negative. This uses only linearity of expectation, not independence. A strict bound <3 guarantees an index with at most two odd hits, INCLUDING possible zero-residue coordinates. Apply the existing TWO-ODD-COORDINATES Catalan support theorem (or its single/zero-coordinate cases) to these hit primes, with even Catalan and divisibility at every other odd divisor of M. Then R-F_s-C_t is coprime to M. Dirichlet's theorem gives infinitely many positive odd prime residuals in this fixed residue class, hence infinitely many represented targets. The earlier generation-20 relative-density and multiplicity conclusions apply. This is an existence statement about each progression, not every member of it.

## Finite verification and infinite tail

Use the unchanged generation-27 short-period inventory (123 odd primes with P_p<=180). It factors gcd(F_d,F_(d+1)-1), d<=180, and recursively certifies all factors by Lucas criteria. All multipliers in the new certificate are <=45, with exact odd supports. The p=5 repeated-root case is in this inventory. For p!=5 and effective Q=P_p/gcd(P_p,m), the prior generation-30 parity-refined collision bound for arbitrary m gives V_p for a fixed m at most min(1,c/phi(Q)), with c=2 if m odd or 4|Q, otherwise c=1. This is the same bound used in generation 33. The pair period is even for odd p because the Fibonacci matrix has determinant -1. For P_p>100000, phi(Q)^2>=Q/2 (multiply the prime-power identities; only the factor 2^1 contributes 1/2), and Q>=P_p/m. Hence phi(Q)>=floor(sqrt(100000/(2m))). Use min(1,2/max(1,floor(sqrt(100000/(2m))))) for the infinite tail. For 182<=P_p<=100000 enumerate every even P_p, whether realized or not. Compute each bound with upward integer rounding at denominator 2^30, and the maximum weighted sum. The independent replay uses denominator 10^9. Both are conservative exact rational upper bounds; no floating calculation enters verification.

The integer weight certificate covers all 32 odd and 64 even anchor subsets; 28 and 54 leaves respectively use positive charge. Primary exact worst upper bounds are 24964497423/8589934592 and 71854753/24000000, both <3. The independent bounds are 4650000003/1600000000 and 71854753/24000000. There are 49,910 finite even periods and one analytic tail profile. The verification checks all 22 used multipliers. The two programs share the exact earlier prime inventory; the second independently uses fast doubling, tests period minimality, factors multiplier support by division to 1, computes totients by smallest-prime-factor recurrence, and accumulates signed residue counts. This is independent arithmetic replay, not independent analytical review or Lean.

Discovery used a new linear program with charge, refund and top-k excess variables, and separation over the finite tail profiles. Floating LP is solely a discovery device. Odd-13 and even-19 trials are not complete: odd-13 had two failing unconditioned leaves and even-19 six. Conditioning on p=19 resolves the odd-13 mask 12 but the mask 14 residue 2 at p=19 with residues 8 or 9 at p=17 remained above 3, even with larger multipliers. These are failed sufficient tests, not counterexamples. The present theorem does not claim these cutoffs.

Reproduce from this directory:
    python verify.py >verify-result.json
    python cross.py >cross-result.json
Discovery (optional, SciPy):
    python discover.py 1 12
    python discover.py 0 18

Dependencies and attribution: generation 27 inventory and zero rank, generation 30 parity period lemma, generation 33 safe multipliers, generation 20 local admissibility, TWO-ODD-COORDINATES (earlier Erdős–Graham–Ruzsa–Straus and Han Yu references). Original target remains unresolved.
