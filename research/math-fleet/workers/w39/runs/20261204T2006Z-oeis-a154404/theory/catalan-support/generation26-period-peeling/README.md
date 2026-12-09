# Period peeling for Fibonacci–Catalan progression obstructions (generation 26)

**Scope.** A structural strengthening of generation 25's fixed-modulus result. This does not settle universal registered positivity, find a counterexample, or claim formal Lean verification. All prior Catalan support inputs and the exact weighted bounds are retained, with their original scope and attribution.

Let M be a positive even modulus, R a residue, and S its finite set of odd prime divisors. Write a_p=R mod p. As before, a hit at index s means F_s=a_p mod p. Restrict to the opposite Fibonacci-value parity to R (3 divides s for odd R, 3 does not divide s for even R). Put

    A(M,R)={t>=1: exists s>=2, gcd(R-F_s-C_t,M)=1}.

We show that large sets of wheel primes can be deleted without destroying the existence of a Fibonacci index with at most two hits. In particular, the 20/28-prime generation 25 sufficient conditions extend to arbitrarily many odd primes in M.

## 1. Effective periods

Write P_p for the full period of the Fibonacci pair modulo p, and z_p for the least positive index with F_z=0 modulo p. Set Q_p=z_p if a_p=0, and Q_p=P_p otherwise. Each hit predicate is periodic modulo Q_p.

Indeed, with A=[[0,1],[1,1]] over F_p, A^s has off-diagonal entry F_s and diagonal entries F_(s-1), F_(s+1) for positive s. When F_s=0 those entries are equal, so A^s is a scalar invertible matrix. Conversely a scalar A^s has F_s=0 (also at s=0). The set of integer powers s for which A^s is scalar is a subgroup of Z, hence precisely the multiples of z_p. The pair period P_p equals the order of A, by the same explicit matrix formula at a return of (0,1). In particular P_p is even for odd p, by its determinant. Cassini's identity and distinct pair states give at most two hits per full period when the index parity is fixed, as in generation 21.

## 2. A group deletion and quantitative lifting

For the current S put T=lcm(6, Q_p for p in S). Choose a prime ell dividing T such that L=T/ell is still divisible by 6. Let G be precisely the primes p in S for which Q_p does not divide L, i.e. those attaining the maximum ell-adic exponent in T. Define

    h(G,ell) = |G|                         if ell=2,
              2*#{p in G:a_p !=0} + #{p in G:a_p=0}   if ell is odd.

If h(G,ell)<ell, delete all of G. For every residue s modulo L, at least ell-h(G,ell) of the ell extensions s+jL modulo T avoid hits at every p in G, while preserving all hits at S\G and preserving both index parity and Fibonacci-value parity.

Proof: all retained predicates have periods dividing L. For p in G, Q_p/gcd(Q_p,L)=ell since Q_p divides T and fails to divide L. If a_p=0, the linear congruence s+jL=0 mod z_p has at most one solution among 0<=j<ell. If a_p!=0, these ell indices are distinct modulo P_p and share their index parity (L is even), so the Cassini bound gives at most two hits. For ell=2 the sharper bound of one holds: A^L has order 2 because P_p/gcd(P_p,L)=2. Its determinant is 1. Over the odd characteristic field its minimal polynomial divides X^2-1 with distinct roots, hence it is diagonalizable with eigenvalues +/-1. Nonidentity and determinant 1 force both eigenvalues -1, so A^L=-I. Thus F_(s+L)=-F_s modulo p, and these cannot both equal the specified nonzero a_p. The union bound over G proves the extension claim.

This proof uses no assumption of independence of residues. It applies to all odd primes, including 5. In the parity-restricted uniform distribution over T, the proportion of indices having at most two hits is at least (1-h/ell) times the corresponding proportion for S\G over its own effective period lcm(6,Q_p:p in S\G). To see this, the latter divides L, so lifting to L preserves the proportion exactly; each good class has at least ell-h extensions with no extra hits. The same reasoning works for any fixed hit threshold.

Repeat deletions, recomputing T each time, until no deletion is chosen. The process terminates since each actual deletion removes at least one prime. Any sequence is valid; uniqueness or minimality of the terminal core is not asserted. If a resulting core has at most 20 primes for odd R, or at most 28 for even R, the generation 25 certificate supplies an opposite-parity index with at most two hits in the core. Lifting through the reverse sequence produces an index with at most two hits in the entire original S. Translate by T to ensure s>=2. Apply the previously proved zero-, one-, or two-odd-prime Catalan support construction to obtain arbitrarily large even Catalans, units on those hit primes and zero at all other odd primes of M. Therefore A(M,R) is infinite. The earlier generation 20 progression-density theorem applies. Nothing here excludes an exceptional individual target.

For every terminal core of size k, each prime ell with v_ell(T)>v_ell(6) must be supported at its maximum exponent by at least two primes, and if ell is odd then 2*#{nonzero-residue primes in G}+#{zero-residue primes in G}>=ell. In particular ell<=2k for odd ell, so the period lcm of a terminal core has no prime factor exceeding max(3,2k). This is a restriction on the support of an obstruction, not a bound on its cardinality or on period exponents.

## 3. An unbounded family beyond the numerical thresholds

Start with any finite odd-prime set S0 of size at most 20 (odd R) or 28 (even R). Choose any number of distinct prime indices ell>=5 not dividing lcm(6,P_p:p in S0). For each ell choose one prime p_ell dividing the integer F_ell. Such a prime exists because F_ell>1, and it is odd because ell is not divisible by 3. Its rank z divides ell by the scalar-matrix argument, and cannot be 1 since F_1=1. Thus z=ell. Moreover A^ell=lambda I, so lambda^2=det(A^ell)=-1 modulo p_ell. The scalar has exact order 4; hence P_(p_ell)=4ell. Distinct chosen indices produce distinct primes (their ranks differ), none in S0. In the enlarged set every added prime is alone at the maximal exponent of its own ell, regardless of R, because no other added period contains ell. Its group has h<=2<ell, so it can be removed. Thus for *every* residue of the relevant parity, an even modulus with precisely this enlarged odd-prime support (arbitrary positive exponents) has infinitely many admissible Catalan rows. In particular the number of odd prime factors can be arbitrarily large; the earlier numerical cutoffs alone cannot certify this family. No factorization oracle or primitive-divisor theorem is needed for existence.

## 4. Reproduction and limitations

Run ordinary Python 3 (without -O) on regression.py. It independently enumerates the full Fibonacci pair cycles for odd primes <=101, checks the zero periods and odd-rank full-period identity, generates 1,600 deterministic finite wheel instances with independently chosen target residues, checks individual fiber and simultaneous extension bounds, and when T<=6000 exhaustively compares both eligible parity densities. The initial test harness incorrectly assumed a second zero appears strictly inside every full period; the corrected harness includes the endpoint P. The final run passed 70,206 sampled lift cosets and 7,638 full density checks. This is a finite arithmetic regression, not a substitute for the general written proof.

Prior inputs: ../generation25-conditional-wheel/README.md, ../generation21-weighted-wheel/README.md, ../CASSINI-STATE-BOUND.md, ../SINGLE-COORDINATE.md, ../TWO-ODD-COORDINATES.md, ../generation20-local-admissibility/README.md. The underlying two-coordinate result credits Erdős–Graham–Ruzsa–Straus and Han Yu as in that earlier note. No independent analytical review, Lean validation or external novelty claim is made for the present deduction. The full conjecture is unresolved. Next: combine group peeling with conditional weight optimization on surviving cores, seek a stronger treatment of three odd hit primes, and continue disjoint full-target counterexample/proof work.
