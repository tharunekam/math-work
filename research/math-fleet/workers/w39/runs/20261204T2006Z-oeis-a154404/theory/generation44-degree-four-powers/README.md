# Core 6: arbitrary repeated support powers at degree four

W39 generation 44. Strengthens 1a65fc5cad70b0d98a3e9a6ae1ffc361f8ae4dc4 without a bound on the exponents of the support primes. Only the new repeated-power cases are enumerated; the 1815 squarefree cases and the earlier singleton checks are inherited. The degree condition below is on distinct exact extra parts, not on distinct prime sets.

## Theorem

Let M be positive even and R a residue. For each odd p dividing M with R nonzero modulo p, assume its exact Fibonacci matrix period P_p divides 6q and q divides P_p for some positive integer q coprime to 6. (Equivalently, q is the part of P_p supported on primes >=5, and the remaining period divides 6.) Form one vertex for each distinct nontrivial q occurring; two distinct vertices are adjacent if gcd(q,q')>1. If this graph has maximum degree four, then the progression R mod M contains infinitely many represented positive integers.

There is no bound on the exponents of the primes in q, the cardinality of a support, the number of groups, the powers in M, or periods at zero-residue coordinates. Distinct q with identical supports are separate adjacent vertices; no claim is made for arbitrarily many exponent vectors compressed into one vertex of degree four.

## 1. Unbounded powers in the capacity argument

The primitive Lucas quotient theorem of generation42-primitive-cycles, section 1, was already proved for every odd q>1, not just squarefree q. Its bound J<2 alpha^(3 phi(q)) and the divisibility of J by every eligible p apply because gcd(q,6)=1, q|P_p, P_p|6q. Its one-hit input also persists: P_p is even with 2-adic valuation one, p=5 cannot have such a period, nonsplit primes are excluded, and eligible primes are 1 mod 2q. Conditional on a fixed unit modulo 6, different unit classes modulo q give different Fibonacci index classes modulo P_p (m=2 or 6 is coprime to q), and no pair of distinct even index classes hits the same residue.

For a prime power l^a with l>=5,

    phi(l^a)^7 / (l^a)^6 = l^(a-7)*(l-1)^7 >= l^(-6)*(l-1)^7 >= 1.

By multiplicativity, phi(q)>=q^(6/7) for every q in the theorem. Therefore the large-q argument of generation44-degree-four-core6 is literally unchanged: for q>=10000, h/phi(q)<27/256, with no exponent or support-cardinality restriction.

For q<10000 that is not squarefree, write q=b*r where r=rad(q), b=q/r. The nonzero Mobius terms have e=b*product(S) over subsets S of the primes of r, and signs (-1)^(omega(r)-|S|). The two new programs calculate those exact quotients (fast doubling and ordered prime-power generation versus linear Lucas recurrence and SPF integer census). They enumerate every such q, 290 rows, and remove all eligible primes up to 2^24 with full valuation. The same cofactor bit-length bound gives h. Only q=25 exceeds 27/256, with h=4, phi(q)=20, and J fully removed by 101,151,12301,18451. In conjunction with the squarefree census the exceptions among all composite q are exactly the five upper-bound exceptions 25,35,65,95,155. All contain 5.

## 2. Joint avoidance in a prime-power probability space

For each prime l in the finite family choose an independent uniform unit modulo l^E, with E the maximum exponent of l over the family. Projection to units modulo l^a, a<=E, is surjective with equal-size fibers. Thus each exact q vertex sees an initially uniform tuple with phi(q) outcomes, so the above probabilities apply even when two q use different powers of the same l.

Condition first only on the vertices q that are prime (not every singleton-support vertex). The previous singleton bounds apply: the q=5 and q=7 bad events are at least two hits, all other prime-q events are any hit, and their probabilities are <=1/4. They use independent distinct prime variables; the conditioned distribution remains a product of the uniformly restricted highest-power unit spaces, with at least 3/4 of the original mass for each affected variable. The remaining vertices, including q=l^a for a>=2, have bad events defined as any hit.

Use the identical degree-aware induction from the preceding degree-four theorem with x=1/4. It needs only a product distribution and joint independence of an event from nonneighbors, both still true after prime-q conditioning. If c is the number of removed prime-q neighbors, and d the remaining degree, c+d<=4, and for every regular remaining vertex with d>=1,

    p'<= (27/256)*(4/3)^c <= (1/4)*(3/4)^(d-1).

For d=0 the bound is <=1/3. Induction yields positive probability of all regular absences and the same cavity bound x for any regular vertex whose conditioning set omits one of its neighbors.

The exceptional clique can now have size k=1,...,5. Each vertex has at most 5-k neighbors outside that clique, so after all prime-q restrictions and all regular absences its conditional bad probability is at most p*(4/3)^(5-k). Summing the k largest weights from 4/20,4/24,7/48,8/72,13/120 gives exact upper bounds

    256/405, 352/405, 41/45, 449/540, 527/720

respectively. Each is below one, so all exceptions can be avoided jointly. The case k=0 needs no additional conditioning. Only one hit each in q=5 and q=7 can remain. No other prime-power vertex is charged a hit.

## 3. Transfer and limits

Extend the selected unit to all relevant pair periods, including those for zero-residue odd primes. As in the earlier theorem, no zero-residue odd prime hits because the Fibonacci zero rank would have to divide m and F_2=1, F_6=8. The parity of F_(m*u) is opposite R. The reviewed two-odd-prime Catalan support construction makes the residual a unit at every prime dividing M while keeping it odd. Dirichlet then produces infinitely many represented members of the specified progression.

The new theorem removes the squarefree restriction entirely under the exact-extra-part graph hypothesis. It does not prove the full Hou–Zeng conjecture: a fixed progression containing infinitely many represented members does not imply each member is represented. The finite independent arithmetic replays are not a Lean proof or a separate analytical review. The symbolic argument inherits the cited prior work and prior-art references. Unrestricted graph degree and arbitrarily many overlapping exponent vectors remain open. No upstream filing is warranted.
