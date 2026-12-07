# Distinguished primes 7 and 11: forced exponent-prime divisibility and degree >=5

Isolated W13 delegated support, preserving W49's registered generation 4 and W13 principal state. Reservation 193cef7c7689788129304d46eb2ada3e94b4eec3. This is ordinary mathematics, not a kernel-verified root proof.

Let W=360360, tau be the positive divisor count, and Good(n) mean tau(n-j)<=j+2 for every 0<j<n. Assume ell>13 prime, d>=1, tau(r)=2*ell^d, r>0, n+2=r+2*ell^d, W|n, and q in {7,11} is the unique odd-exponent prime of r. We use the preceding exponent-product representation: r=q*B^(ell-1), each nondistinguished prime has exponent ell^h-1 with h>=1, q has exponent 2*ell^h-1 with h>=0, and the sum of h is d. Since r is even, 2|B. Write A=ell^d.

**Theorem:** Good(n) implies ell|r and d>=5. Moreover, if 4|d then d>=8. The low-degree exclusion when ell|r requires no Good hypothesis.

## 1. Actual successors when ell does not divide r

By Fermat, n+2=q modulo ell. If q=7 then 5*ell|n-5 (5|n), and if q=11 then 9*ell|n-9 (9|n). These products are coprime factorizations. For every integer ell>=17, 7*2^(ell-1)>(9*ell)^2: at 17 the two sides are 458752 and 23409; the induction follows since 2*ell^2>(ell+1)^2. Each of n-5 and n-9 exceeds r>=q*2^(ell-1), since 2*A-2>=32. All divisors of 5*ell or 9*ell are therefore strictly below the square root of the corresponding shifted integer. Pairing each with its distinct complement gives tau(n-5)>=8>7 or tau(n-9)>=12>11. Thus the whole ell-not-dividing-r case is excluded, at actual successors of r, for all d. If r is a strict record, the next strict record is no later than n-5 or n-9, respectively. No analytic assumptions.

## 2. Structural forced primes

As in previous support, if d is odd then ell=1 mod4: otherwise A=3 mod4, r=4 mod8 and v2(r)=2, contradicting 3 not dividing tau(r). For q=7, 5|r for every d: if d is even then A=1 or 4 mod5, and A=4 would require r=4 mod5, impossible for 7 times a square. If d is odd then ell-1 is a multiple of 4, so r=0 or 2 mod5; r=2 would require A=0 mod5, impossible. Thus 5|r in both cases. When d is even, 3|r since A=1 mod3.

For q=11, 3|r for every d: r is 11 times a square, so r=0 or 2 mod3. If A=2 mod3 then r=1 mod3, impossible. Hence A=1 mod3 and 3|r.

If 4|d then A=1 mod5, so 5|r regardless of q. Also A is a fourth power of a unit modulo 13; such powers are 1,3,9. Hence r=2-2*A modulo13 is 0,9,10, each either zero or a quadratic residue. Both 7 and 11 are quadratic nonresidues modulo13, so r=q times a square forces 13|r. This proves the fourth-degree restriction for all multiples of four, not just d=4. The finite table in the Lean draft checks it directly for both multipliers.

Assume ell|r now. For q=7, distinct nondistinguished primes 2,5,ell consume at least three units of d; if d is even, 3 consumes another. For q=11, distinct 2,3,ell consume three units. Thus d=1,2 impossible in either case. If 4|d, the five distinct nondistinguished primes 2,3,5,13,ell consume five units, so d>=8. Here for q=7, 3 is forced by even d; for q=11 it was forced universally. This excludes d=4 outright, without Good.

## 3. Cubic impossibility

If d=3 and q=7, degree exhaustion gives exactly r=7*(10*ell)^(ell-1), since 2,5,ell are forced. In particular 3 does not divide r. The wheel modulo3 requires A=2 mod3 (if A=1 it would give 3|r); hence ell=2 mod3. Odd d forces ell=1 mod4, so ell-1=4 mod12. Since ell>13, 10*ell is a unit mod13. Writing a=ell mod13, the wheel requires 7*(10*a)^4+2*a^3=2 mod13. For a=1,...,12 the left residues are [10,1,0,5,11,10,4,5,9,9,8,6]; none is 2. Contradiction.

If d=3 and q=11, exhaustion gives r=11*(6*ell)^(ell-1). Since 3|r, A=1 mod3 and ell=1 mod3; odd d gives ell=1 mod4. Thus ell-1=0 mod12, and the wheel modulo13 would give 11+2*a^3=2 mod13. The left residues are [0,1,0,9,1,1,8,8,0,9,8,9]; none is 2. Contradiction. Both cubic classifications are exact and do not require a strict-record or Good hypothesis.

## 4. Replay and boundary

Python and an independent JS implementation enumerate all 69120 units mod W and test the four minimal exhausted patterns; all have zero surviving classes. Modular exponent reduction uses e=60+((a-1) mod60), since W's prime-power unit-group orders divide 60, and a nonunit base is zero after an exponent >=60 (or actual ell-1>=16). The enumeration is a check on the proofs, not their basis. The independent cubic and fourth-power residue tables agree byte for byte. The universal inequalities were proved above, not inferred from the sampled induction checks. The Lean draft reuses the previously checked paired-divisor lemma, with finite congruence tables and new packing bridges. It does not yet formally integrate the representation or modular period argument. Local lake is missing, direct git DNS fails, and current upstream pins were not refreshed. No root proof, official checker acceptance, or upstream submission. Remaining: ell|r with d>=5, other distinguished primes, non-prime-power gaps, and uncompiled support modules.
