# Generation 33: safe multiplier distributions depending on nonzero support

## Scope

This strengthens the fixed-progression local-admissibility theorem, NOT universal positivity of OEIS A154404. Use the definitions and two-odd-coordinate Catalan support theorem of the existing lane. Let M be even and R an integer residue. Let S consist of odd prime divisors p of M with R nonzero modulo p. The other prime factors can be arbitrarily numerous and have arbitrary powers. The results below show infinitely many represented members of each such progression when |S| <= 11 for odd R or |S| <= 15 for even R. Previous unconditional nonzero-support cutoffs were 10 and 13.

## Safe multipliers

Let T=lcm(6,P_p : odd p|M), P_p the Fibonacci pair period. A positive m is safe if 3|m exactly when R is odd and all odd prime divisors of F_m belong to S. Choose u uniformly among units modulo T and s=m u, using a positive representative (which may be increased by T to make s>=2). The zero rank z_p divides P_p, and F_s=0 mod p iff z_p|s; this follows from the Fibonacci matrix identity/zero-rank property used in generation 27. Since u is coprime to z_p, F_s=0 mod p iff z_p|m. Thus every zero-residue odd coordinate is avoided. A coordinate in S dividing F_m also cannot hit. The parity of F_s is opposite R, since u is coprime to 3.

For a distribution on safe multipliers m with positive integer weights w_m and W their sum, the exact marginal probability V_p(a) of a hit at p in S, a=R mod p !=0, is the sum over m and units u modulo P_p of w_m times the indicator F_(mu)=a, divided by W phi(P_p). Unit reduction is surjective with equal fibers. No statistical independence is used.

The generation-30 parity-refined quadratic collision bound holds for arbitrary m: for odd p !=5 put Q=P_p/gcd(P_p,m). At fixed parity the Binet quadratic yields at most two distinct exponents of A^m in the unit classes modulo Q. For even m a double hit forces u1+u2=Q/2 modulo Q and hence 4|Q, as proved there (if Q odd there cannot be -I). Thus the marginal for m is at most min(1,c/phi(Q)), c=2 for odd m or 4|Q, c=1 otherwise. This does not require F_m to be a unit at p. The p=5 case is treated exactly in the short inventory.

The odd primes with P_p<=180 are exactly the odd factors of gcd(F_d,F_(d+1)-1), d=1,...,180, checked by the earlier generation-27 inventory routine; all factors are recursively certified by full Lucas criteria. For even P>180 use the weighted quadratic bound. For P>100000, phi(Q)^2>=Q/2 and Q>=P/m, so phi(Q)>=floor(sqrt(100000/(2m))) (the inequality is strict before flooring), giving the rational upper bound in the verifier. The finite range 182..100000 and this infinite tail together give a common marginal upper bound B. Coordinatewise dominated vectors may be removed since weights are nonnegative; the cross-check retains every distinct vector.

## Conditional certificate

Take a finite anchor set H contained in the short inventory; condition on D=S intersect H. Every m used in that leaf has odd support of F_m contained in D, established by division to 1. For each short prime define U_p=max_{a!=0} V_p(a), including zero if no nonzero value occurs. The expectation of the number of odd hits is at most

  sum_{p in D} U_p + sum of the largest k-|D| entries
       from {U_p : p short, p not in H} union {k copies of B},

where k is the claimed cardinality bound on S. This overbounds all actual sets, including fewer than k coordinates. A strict bound <3 implies some sample has at most two odd hits. At this Fibonacci index the prior two-odd-coordinate Catalan support theorem supplies infinitely many even Catalan numbers that are units at precisely the hit odd coordinates of M and divisible by the others. Consequently R-F_s-C_t is coprime to M. Dirichlet then gives infinitely many represented members of the progression; the earlier generation-20 relative-density and multiplicity theorem applies. The proof uses only prime divisors, so no restriction on their exponents.

The certificate covers every anchor subset (32 odd, 64 even). The worst exact expectation bounds are 107/36 for odd R, k=11, H={3,5,17,19,61}; and 3697/1260 for even R, k=15, H={3,5,7,13,17,11}. Both are strictly below 3. Weights were discovered by floating linear programming, then certified solely with exact arithmetic; no solver claim is used in the theorem. For discovery, minimize a weighted sum of forced maxima plus the sum of the largest k-|D| optional maxima/tail copies, using the standard nonnegative threshold/excess linearization. Allow m<=72 satisfying the safety condition. Higher tests (odd 12 and even 16) did not certify every leaf, even after splitting on a selected residue; they are not impossibility results.

## Escape from generation 32's twelve-prime restricted cover

For S={3,7,11,17,19,23,31,41,61,107,2521,103681}, m=72 is safe when R is odd and every prime of S is nonzero. Its odd prime support is contained in S (division of F_72 is verified). The relevant pair periods divide 720, and the four index classes 72,216,504,648 modulo 720 are equally likely under unit sampling. In the listed prime order the maximal nonzero marginals are 0,0,1/4,0,0,0,1/4,1/4,1/4,0,1/4,0. Their sum is 5/4, so at most one hit is possible for some class, for EVERY nonzero residue assignment on this wheel, even with arbitrarily many additional zero-residue prime factors. This bypasses the earlier obstruction restricted to multipliers 3 and 6. It does not assert a global twelve-prime cutoff or a solution to the conjecture.

## Reproduce

Python 3 with SymPy:
  python verify.py > verify-result.json
  python cross.py > cross-result.txt

The inventory reuses the previous W39 generation-27 factorization/primality routine with original attribution; no probable-prime result is accepted. The cross-check uses fast doubling, the divisor-sum totient identity and exact integer inequalities over every distinct tail profile, rather than the first verifier's prime sieve, recurrence and dominance pruning. It shares the prime inventory and certificate; this is independent arithmetic replay, not independent analytical review or Lean verification.

Prior art and dependencies: generation-27 correlation wheel, generation-30 parity-refined collision lemma, generation-31 conditional fibers, generation-32 three-hit cover, TWO-ODD-COORDINATES (earlier Erdős–Graham–Ruzsa–Straus and Han Yu references), generation-20 local-admissibility theorem. Full original target remains unresolved.
