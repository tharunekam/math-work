# Generation 32: independent conditional-period components

Scope: fixed-progression local admissibility, not universal positivity, not a counterexample. This extends the conditional unit-fiber theorem of generation 31; the short-core certificates, zero-residue treatment, two-odd-coordinate Catalan theorem and cited prior art are unchanged.

## Component theorem

Use the notation and hypotheses of generation 31: fixed even M, residue R, m0=3 for odd R and 1 for even R, m in {m0,2m0}, certified core K, core period L=lcm(6,Q_p(m0):p in K), fixed unit u0 modulo L, h core hits (h<=2), and tail D of distinct odd nonzero-residue primes. Write Q_p=P_p/gcd(P_p,m), d_p=gcd(Q_p,L), N_p=phi(Q_p)/phi(d_p), c_p the conditional hit bound from generation 31 (or the exact maximum or exact hit count for the given target). Let B_p=c_p/N_p.

For each tail prime define its free support E_p={ell prime : v_ell(Q_p)>v_ell(L)}. Partition D into connected components G of the intersection graph of the E_p (including isolated vertices with empty support). Define L_G=lcm(L,Q_p:p in G), B_G=sum_{p in G} B_p. If

    h + sum_G floor(B_G) <= 2,

there is an allowed Fibonacci index with at most two total odd hits. In particular, if every B_G<1, there is an index with no tail hits, retaining the core's h. The same conclusion holds with any partition into groups having pairwise disjoint unions of free supports, and with the exact minimum number of hits in a group in place of its first-moment bound.

Proof. For each G, choose uniformly from units modulo L_G reducing to u0 modulo L. Generation 31 gives expected hits in G at most B_G. Since the hit count is integer, at least one lift u_G has at most floor(B_G) hits. This is true even if B_G is an integer. For distinct groups, gcd(L_G,L_H)=L: at any prime ell, at most one group increases the ell-exponent over that in L, and all group moduli are multiples of L. Thus the chosen u_G are pairwise compatible. The generalized CRT yields u modulo lcm_G L_G, reducing to each u_G, and u is a unit since it is a unit at every prime dividing a group modulus. If D is empty, use u0. All core hits and all chosen group hit counts are preserved. No statistical independence of the individual prime hits within a component is required. Moreover arbitrary other zero-residue prime factors, including prime powers, can be handled by the same unit-extension argument from generation 31: the zero rank divides P_p and, for a unit u modulo the enlarged period, cannot divide m*u unless it divides m, whereas F_m is a power of two. The parity is opposite R. Apply the previously established two-odd-coordinate Catalan-support theorem and Dirichlet as in generation 31. This proves infinitely many represented integers (and the earlier relative-density/multiplicity conclusions), not representation of every target.

The group budgets are genuinely componentwise, not a bound on the total unconditional or conditional expectation. In particular an arbitrary number of components of budget <1 is allowed. For illustration, choose distinct prime indices ell>=7 not dividing L, taking one prime divisor p of F_ell for each ell. The Fibonacci zero rank is ell: the least positive rank divides ell by the Fibonacci divisibility identity and cannot be 1. Since A^ell=F_ell A+F_(ell-1)I, A^ell is scalar with determinant -1, so that scalar has order 4 for odd p. Consequently P_p=4ell (the zero rank divides the pair order, and A^ell has order 4). Different ell give distinct p. Enlarge L to lcm(L,4) and lift the known core class before conditioning. Then Q_p is 4ell or 2ell according to the parity of m, N_p=ell-1, and c_p=1 by generation 31. These singleton components impose no aggregate bound. This particular example is also covered by earlier peeling; the strict improvement below uses nonpeelable groups.

## Explicit nonpeelable wheels beyond generation 31

Keep the odd and even cores of generation 31 (10 and 13 primes, L=120 and 360). Keep its eight-prime tail A, with periods 768 and 864. Append tail B:

    period 250: 251
    period 750: 751, 2251
    period 1500: 9001, 169501
    period 200: 401, 570601
    period 600: 601

All listed primes are distinct from the core and A. For each multiplier, free support of A is contained in {2,3}, and that of B is {5}. The five B primes of highest 5-power have N_p=25 and the other three N_p=5. All have c_p=1 in every compatible unit fiber. Thus B's budget is 5/25+3/5=4/5, whereas A's budgets are the generation-31 values 11/24 for the odd multiplier and 11/12 for the even multiplier. Each component has budget <1; the sums are 151/120 and 103/60, both >1. Consequently the residue-independent simultaneous budget <1 from generation 31 does not certify these tails for an arbitrary core witness with h=2. The component theorem does so for BOTH multipliers and EVERY choice of nonzero residues, giving explicit wheels with 26 odd nonzero primes or 29 even-target nonzero primes, plus arbitrarily many zero-residue factors.

For each multiplier, the full effective modulus has prime support {2,3,5}. Its top 2-, 3-, and 5-power groups contain 4,4,5 primes, respectively, versus unit fiber sizes 2,3,5. Hence the earlier zero-charge group-peeling criterion cannot start. This is a strict extension of those particular sufficient criteria, not a claim that every earlier or possible method fails, nor that actual minimum hits ever attain the first-moment bound.

## Reproducibility

Run Python 3 (no -O):
    python verify.py > result.json
    python cross.py > cross.json

The first uses exact trial division and direct Fibonacci-pair recurrence, checks every example prime/period, every compatible unit fiber, both group budgets and all top-power peeling obstructions. The second independently computes primality by a sieve and exact trial divisors, uses fast doubling and divisor tests for exact periods, checks conditional injectivity and reconstructs the two-component CRT product by enumerating all full unit classes. The output digests and exact counts are in RECEIPT.json. The symbolic deduction and two arithmetic implementations are not Lean verification or independent analytical review. The full root remains unresolved. No upstream filing.

Dependencies and credit: generation 20 local admissibility, generation 26 zero-residue wheel, generation 27 odd-ten/even-thirteen, generation 29/30 unit-fiber and parity refinement, generation 31 conditional fibers, TWO-ODD-COORDINATES and its Erdős–Graham–Ruzsa–Straus/Han Yu references.
