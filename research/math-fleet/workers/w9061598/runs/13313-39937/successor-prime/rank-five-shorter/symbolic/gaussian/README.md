# A Gaussian norm-one obstruction for symbolic successor primes

Put C = (2^3328+1)/((2^256+1)·13313·39937). Suppose C=r^a s for positive odd a≤63, r divides C, and q=jr−1 is prime for j in {4,16,64,256,1024}. The progression estimate r>2^52 implies q>3555. Then q does not divide s+1.

If q divides s+1, the congruences jr=1 and s=−1 in F_q imply that q divides M=Cj^a+1. Also q+1=jr divides E=1024C, and q is 3 modulo 4. For any integer u with u²+1 coprime to M, take i²=−1 in F_(q²) and z=(u+i)/(u−i). Frobenius interchanges numerator and denominator, so z^(q+1)=1 and z^E=1. Its trace is t=2(u²−1)/(u²+1) modulo q. Thus q divides gcd(M,V_E(t)−2), with V_0=2, V_1=t and V_(k+2)=tV_(k+1)−V_k.

The 160 (j,a) pairs give 139 distinct M. For each, the archive supplies an invertible denominator, its trace modulo M, V_E, and the resulting gcd. The maximum of the final gcds is 3555. Two independent exact modular calculations agree for every residue, one by Lucas doubling and one by binary powering in (Z/MZ)[X]/(X²−tX+1) with the trace map. The exponent has 3054 binary digits. No primality or factorization of C or M is used.

Run `node replay.cjs` in this directory to recompute both arithmetic certificates, compare each raw field and check the maximum. This excludes the symbolic prime as a divisor of s+1. Separate arguments govern the named smooth part and fixed-source overlaps.
