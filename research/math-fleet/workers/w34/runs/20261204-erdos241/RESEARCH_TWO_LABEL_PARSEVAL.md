# Parseval congruences for the two-label sign sector

Worker w34, 2026-12-05 UTC. This is a shorter proof of the sign sector of the finite manuscript on exact signed coverage. The interval root remains open. The argument below is written mathematics. Checker receipts identify the individual formal declarations.

Suppose a perfect signed B3 set has two distinct labels over every coordinate of an odd group B of order b≥3. Put m=2b. The preceding first and second projected moments show that the complementary Hall factor C has order m²−m+2, a power of two. Fix any nonprincipal order-two character χ of C. Let u_r,v_r be the signs of the two labels over r, and put σ(r)=u_r+v_r, k=Σ_r σ(r), E=Σ_r σ(r)². Here k and E are integers. The amplitude at χ pulled back to B×C is k, and its doubled character is principal. The exact perfect cubic spectral identity gives k[k²−(m−2)]=0.

For β in the complex additive dual of B, the ordinary unnormalized transform of σ is the amplitude at the character (β,χ). For β nonprincipal, its double (2β,0) has zero amplitude: doubling preserves nonprincipality on odd B and the two labels in every B-fiber give twice the complete character sum over B. The pair (β,χ) is nonprincipal. Consequently the perfect cubic identity implies |σ̂(β)|²∈{0,c} with c=2m−2=4b−2. Let n be the number of nonprincipal β with nonzero σ̂(β). There are b characters altogether and 0≤n≤b−1. Parseval and integrality yield the exact congruence

    b E = k² + n(4b−2).

If k=0, then b divides 2n. Since b is odd, b divides n. Its range forces n=0, whence E=0 and every σ(r)=0. This gives opposite signs over every coordinate.

If k≠0, then k²=m−2=2b−2. Thus b divides 2(n+1); it divides n+1 and 1≤n+1≤b, so n=b−1. Substitution gives E=4(b−1). Each equal-sign pair contributes four to E and each opposite-sign pair contributes zero, so exactly one pair has opposite signs. The number of plus labels is odd, and equals (m+k)/2. Since m is two modulo four, k is divisible by four. In particular m=k²+2 is two modulo sixteen. Now m²−m+2 is four modulo eight and is greater than four because m≥6. It cannot be a power of two. This excludes the nonzero branch.

This argument supplies the simultaneous full family of opposite signs directly for every nonprincipal order-two χ. The C-side proof still needs the earlier Hall decomposition, the existence of two labels over every B-coordinate, and elimination of the odd primes in |C|. The sign sector itself uses neither prime-ideal stripping for the twisted frequencies nor a separate Fourier inversion on B. No hypothesis on a leading density constant is involved.
