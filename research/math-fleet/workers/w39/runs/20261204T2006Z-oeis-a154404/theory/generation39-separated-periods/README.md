# Automatic peeling for separated Fibonacci periods

Scope: unconditional written fixed-progression admissibility criterion, not the pointwise Hou–Zeng conjecture. Continues generation 29 unit-fiber peeling, generation 30 parity-period analysis and generation 37/38 primitive-period capacity. Retains the previous two-odd-prime Catalan support and single-prime support theorems. No external novelty or independent analytical review claimed.

Let M be a positive even modulus, R a residue, S the odd primes p dividing M with R nonzero modulo p, and P_p the exact order of the Fibonacci matrix A=[[1,1],[1,0]] over F_p. Fix D divisible by 6. A separated large-prime family consists of coordinates whose periods divide D or D*ell for one prime ell not dividing D; each extra prime ell occurs only to the first power in the ambient period and no coordinate connects two different extra primes. Zero-residue coordinates have no period restriction. Set L>=7 with the integer inequality

    (2*L-1)^(L-1) * 8^(D*L) > 4 * 13^(D*L).        (1)

Suppose all extra primes ell are >=L. If a unit u0 modulo D and a multiplier m in {3,6} for odd R or {1,2} for even R have at most two hits among the coordinates with P_p | D, then the entire progression has infinitely many represented members. The number of extra prime groups, their primes p, zero-residue coordinates and the modulus prime powers are unrestricted. For example, the core condition can be supplied by generation 26's 8/11 theorem using its same two multipliers. This new criterion is structural, not a general improvement of the 91/154 long-period cutoffs.

## Exact capacity identity

Write G(n)=gcd(F_n,F_(n+1)-1), the gcd of the entries of A^n-I. For k>=1, A^k is integral unimodular, so multiplication by A^(-k) preserves this gcd. Hence G(2k) is the gcd of the entries of A^k-A^(-k). Cayley-Hamilton, tr(A^k)=L_k=F_(k+1)+F_(k-1) and det(A^k)=(-1)^k give

    A^k-A^(-k) = F_k (2A-I)   if k is even,
               = L_k I          if k is odd.

Indeed A^k=F_k A+F_(k-1) I, and the entries of 2A-I have gcd 1. Thus G(2k)=F_k for even k and L_k for odd k. In particular G(D*ell) < 2*(13/8)^(D*ell/2), using Binet and phi=(1+sqrt(5))/2 < 13/8. All distinct odd primes p in the ell group divide G(D*ell). Also ell | P_p. For p != 5, over the splitting field of X^2-X-1 the two roots have product -1. In the split case P_p divides p-1; in the nonsplit case Frobenius exchanges them, alpha^(p+1)=beta^(p+1)=-1, so P_p divides 2(p+1). Thus p=+/-1 mod ell, and since p and ell are odd, p >= 2*ell-1. The exceptional p=5 has P_5=20 and cannot occur in any group ell>=7.

By (1), 2L-1 > (13/8)^D, and for ell>=L,

    (2ell-1)^(ell-1) >= (2L-1)^(ell-1) > 4*(13/8)^(D*ell).

If the group contains h>= (ell-1)/2 primes, their product divides G(D*ell) but its square is at least (2ell-1)^(ell-1), exceeding G(D*ell)^2. Contradiction. Thus 2h < ell-1, independently of the factorization of G.

## Unit lifting and admissibility

Start with u0 modulo D. Extend the unit to the product of D and any previously processed distinct extra primes; to adjoin a new ell there are ell-1 unit lifts, since ell is coprime to that product. For each p of the new group, multiplication by m sends these lifts to distinct exponents modulo P_p: ell divides P_p and divides neither m nor the old modulus. Their index parity is fixed because the old modulus is even. The same-parity Binet quadratic has at most two hits of any fixed nonzero Fibonacci residue. Therefore at most 2h < ell-1 unit lifts are hit by any coordinate of the new group. Some lift avoids every one of those hits while preserving all earlier coordinates. Repeat for all groups. Extend the final unit to the lcm with all original pair periods, including the unrestricted zero-residue coordinates. Surjective reduction of unit groups preserves the constructed nonzero-coordinate behavior. No zero-residue odd prime hits: its zero rank divides its pair period and hence divides m if it divides mu, but F_m is a power of two. Shift the index by a positive common period to have s>=2. The Fibonacci parity is opposite R because 3|mu exactly in the odd-target case. Thus R-F_s has at most two zero odd-prime coordinates, and is nonzero modulo 2. The existing two-coordinate Catalan support result gives an even Catalan that is nonzero on those coordinates and zero on all others (zero or singleton cases use the earlier singleton construction). Then R-F_s-C_t is coprime to M, and Dirichlet gives infinitely many primes in this reduced class. This proves the assertion, in fact with infinitely many admissible Catalan rows by the support theorem.

## Unrestricted separated family at D=6

For D=6 the core has no odd primes because G(6)=L_3=4. Integer (1) holds for L=14, so every extra prime ell>=17 is automatically removable. The only remaining primes not dividing 6 are 5,7,11,13. The exact Lucas values and odd prime factorizations are:

| ell | G(6ell) | distinct odd prime factors | max charged hits |
|---:|---:|---|---:|
|5|1364|11,31|1|
|7|24476|29,211|0|
|11|7881196|199,9901|0|
|13|141422324|79,521,859|0|

In each case the same two-hit bound applies (p=5 never occurs). The 5 group has at most four hits across four unit lifts, giving a lift with at most one hit by averaging; the other groups have strictly fewer total hits than lifts. Treat these groups first (or in any order): every lift preserves the prior groups; the same bounds apply when the old modulus includes other extra primes because reducing the ell lifts modulo 6ell gives all ell-1 eligible units with the fixed residue modulo 6. The entire wheel has at most one hit, so the singleton Catalan support theorem already suffices.

Consequently every even-modulus progression for which each nonzero-residue odd prime has pair period dividing 6 or 6ell for some prime ell>=5 has infinitely many represented members, with no cutoff on the number of such nonzero coordinates and no restriction on zero-residue coordinates. For larger D, (1) is only a convenient sufficient bound; e.g. D=12,L=178 and D=24,L=65536 pass. The general theorem permits a nonempty solvable core and arbitrarily many independent large-prime groups.

Reproduce: python automatic_peel.py > automatic_peel.log (no external dependencies). Checks the exact capacity identity on 400 k, three integer threshold inequalities, the complete small-group factorizations by trial division, exact pair periods and 72 fixed-mod-6 local fibers. The proof of the infinite part is symbolic and does not rely on the finite regression. Not Lean-checked, not independently analytically reviewed. Does not handle periods involving several extra primes, repeated extra prime powers, or an arbitrary unpeelable core. No conclusion of universal positivity or counterexample.
