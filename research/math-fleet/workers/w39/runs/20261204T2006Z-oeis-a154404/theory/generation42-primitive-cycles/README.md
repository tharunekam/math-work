# Primitive Lucas capacity and sharp path/cycle avoidance

W39 generation 42. The written deduction improves the generation-41 coupled-period results in two separate ways: primitive cyclotomic capacity removes the support-size restriction, and a path/cycle argument improves the local-lemma threshold for maximum dependency degree two. All statements concern infinitely many members of fixed arithmetic progressions, not universal positivity or a counterexample to OEIS A154404.

## 1. Primitive quotient bound for any odd core

Let d be positive and odd, q>1 odd, and alpha=(1+sqrt(5))/2. For odd e, L_(de)=alpha^(de)-alpha^(-de). Put A=alpha^d, B=alpha^(-d), V=phi(q), and

    J(d,q) = product_(e|q) L_(de)^mu(q/e)
           = B^V Phi_q(A/B),

where Phi_q is the ordinary cyclotomic polynomial and mu the Moebius function. The second equality follows by factoring X^e-Y^e into homogeneous cyclotomic polynomials and Moebius inversion (the total homogeneous degree is sum e*mu(q/e)=phi(q)). A,B are algebraic integer units. For odd q>1, Phi_q is reciprocal and has even degree. The nontrivial conjugation of Q(sqrt(5)) sends (A,B) to (-B,-A), because d is odd, so the homogeneous polynomial is unchanged. Therefore J(d,q) is a positive rational algebraic integer, hence an integer. This argument does not assume an unproved factorization.

Suppose p is an odd prime with exact Fibonacci matrix period P_p dividing 2*d*q, gcd(d,q)=1, and q|P_p. The generation-39 matrix gcd identity gives p|L_(dq), but p does not divide L_(de) for any proper divisor e of q: otherwise the matrix period divides 2*d*e. Thus p|J(d,q), since all proper-divisor Lucas factors are p-units and the full q term has exponent 1. For a set of h distinct such primes, their product divides J(d,q).

Writing z=alpha^(-2d)<2/5 (alpha^2=alpha+1>5/2) gives

    J(d,q) = alpha^(d*V) product_(e|q) (1-z^e)^mu(q/e).

Ignore the numerator factors, which are at most one. The product of the denominator factors is at least 1 minus the sum of z^e over those divisors, and all e are odd. The sum is at most z/(1-z^2)<10/21<1/2. It follows that

    0 < J(d,q) < 2*alpha^(d*V).

Unlike the earlier full-Lucas bound, the exponent is exactly the totient rather than q. This uniform estimate is valid for all odd q>1, including repeated prime powers and arbitrarily many factors. Coprimality of d and q is used in the divisibility application, not in the polynomial identity.

## 2. Smaller probability budget with no support-size condition

Use the setup of generation41-cyclic-prime-powers: an even modulus M, residue R, core periods dividing 30, nonzero-residue odd prime coordinates grouped by exact support S of primes l>=7 with period dividing 30*product l^E_l and containing all l in S. For each l let k_l>=1 be an integer with l>=2^k_l. Fix the core unit with no hits and m=6 for odd R, m=2 for even R. Choose independent uniform units modulo l^E_l. For a fixed exact exponent vector j, put q=product l^j_l, V=phi(q), t=sum k_l*j_l, and h equal to the number of coordinates of that vector. Assume t>=16 (it suffices that sum k_l>=16 for each support).

The previously proved split-prime even-index one-hit lemma applies conditional on the fixed core. Different unit tuples modulo the exact powers give different indices modulo each P_p. Each coordinate hits at most one of V assignments, hence the probability of any hit in this vector is at most h/V. The primes satisfy p=1 mod 2q and p=1 or 4 mod 5. For q coprime to 5, the increasing candidate positive multipliers a_i in p_i=2q*a_i+1 occupy zero and one other residue modulo 5. Hence a_1>=1 and a_i>=2i for i>=2. As in generation41, their product is greater than (4q)^h*h!/2, hence greater than (4qh/3)^h/2 for h>=1.

The primitive bound from section 1 with d=15 makes that product less than 2*alpha^(15V)<2^(1+21V/2), since alpha<1619/1000 and (1619/1000)^10<2^7. Also V>=q^(9/10): for l>=7, (l-1)^10>=l^9 (l*(1-1/l)^10 is increasing and the base case is 6^10>7^9), and this remains true for every positive power of l and products.

If h>=6V/t, then

    4qh/3 >= 8qV/t >= 8q^(19/10)/t >= 2^(9t/5).

The last comparison uses q>=2^t and t<=8*2^(t/10), valid for integers t>=16 by the base case and (17/16)^10<2. The prime product would then exceed 2^(54V/5-1), which is at least 2^(1+21V/2) for V>=7 (here q>=2^16). Contradiction. Thus h/V<6/t.

Consequently the probability of the group hit event A_S is strictly below

    B_S = 6*sum_(1<=j_l<=E_l) 1/(sum_(l in S) k_l*j_l).

The event depends only on its support variables; the intersection graph is a dependency graph, with independence of an event from the joint collection of all nonneighbors. The asymmetric local-lemma proof of generation41 applies unchanged: if 0<x_S<1 and B_S<=x_S*product_(T adjacent S)(1-x_T), there is a zero-hit tuple. This replaces coefficient 7 by 6, and removes the earlier l>=16*r_max restriction completely. No bound on support cardinality is necessary. The conditions t>=16 and l>=7 remain.

## 3. A stronger quarter criterion for paths and cycles

In any finite family of events whose dependency graph has maximum degree two, with the same joint nonneighbor independence, assume every event has probability strictly less than 1/4. Then some outcome avoids every event. Here is a direct proof, not an appeal to an unproved improvement of the symmetric local lemma.

For any path segment of events A_1,...,A_m, induct in order along the path: P(A_i | no A_1,...,A_(i-1)) < 1/2. Indeed, A_i is independent of the joint absences through i-2, and the denominator for additionally imposing absence of A_(i-1) is greater than 1/2 by induction. The base case is the unconditional bound. All absence probabilities stay positive by the chain rule. This works in either direction for every path segment.

For a cycle of length n>=4, the first n-1 events form an induced path. Let I be the joint absence of A_2,...,A_(n-2). It has positive probability, and A_n is independent of I. By the path estimates, P(no A_1 | I)>1/2 (reverse direction), and P(no A_(n-1) | I, no A_1)>1/2 (forward direction). Hence P(no A_1 and no A_(n-1) | I)>1/4. Conditioning on all first n-1 absences therefore gives P(A_n | all first n-1 absent)<1. So all cycle events can be avoided. A triangle is handled by the union bound, as are isolated events. Different graph components here involve disjoint variables, so the assignments can be combined. This establishes a strict quarter-budget criterion for any union of paths and cycles, including mixed support sizes and repeated powers.

Applying it to section 2, B_S<=1/4 for every group suffices. For edge groups of a simple cycle, with all k_l>=k and all E_l<=E, the sufficient threshold is

    k>=ceil(24*Z(2,E)),   Z(2,E)=sum_(1<=i,j<=E) 1/(i+j),

with 2k>=16. For E=1,2,3,4,5 the thresholds are 12,34,60,88,116, respectively (previously 42,119,209,305,405). The elementary bound Z(2,E)<=3E/2-H_E from generation41 gives k>=36E for all E. The exponent E may still grow unboundedly with prime sizes; this is not a claim for arbitrary exponents at one fixed prime.

## 4. Direct squarefree two-support threshold 1812

For an edge with distinct support primes l,l'>=L=1812 and exponent one, put q=l*l', V=(l-1)(l'-1), V0=(L-1)^2=3279721, and B=floor(L^2*V0/3)=3589484089008. If h>=V/4, the lower prime product exceeds B^(V/4)/2, since qV/3>=B. The exact integer inequality

    B*1000^60*V0^8 > 1619^60*(V0+1)^8

holds. Hence the lower product is greater than alpha^(15V)*(1+1/V0)^(2V)/2 >= 2*alpha^(15V), using (1+1/V0)^V0>=2 and V>=V0. This contradicts the primitive bound, so the group hit probability is strictly less than 1/4. Thus **every fixed progression meeting the earlier core/zero-coordinate conditions and having squarefree two-support non-core groups of maximum intersection degree two, with all support primes >=1812, contains infinitely many represented targets**. There is no bound on cycle length. This direct threshold improves the previous sufficient minimum 2^42. The constant 1812 is sufficient, not asserted optimal.

## 5. Transfer to Hou-Zeng and scope

In both criteria choose a zero-hit tuple and extend it to a unit of the entire Fibonacci period lcm, preserving the chosen reductions. The earlier rank argument handles all zero-residue odd-prime coordinates because F_m is a power of two. The Fibonacci index has parity opposite R; the zero-support Catalan theorem supplies a fixed even Catalan divisible by all odd-prime coordinates. Then the residual is coprime to M and odd, and Dirichlet supplies infinitely many positive odd primes in its residue class. This gives the claimed progression result. This transfer uses the already recorded W39 one-hit, rank and Catalan-support lemmas, without changing the registered indices. Their original authorship and prior-art references remain in the preceding packets.

This recovery run re-read the three generation-41 deductions; no flaw was found in their new numerical bound, product comparison or local-lemma steps. It does not claim an independent end-to-end formal audit of inherited facts. The new symbolic proof has not yet been independently analytically reviewed or Lean checked. Two exact arithmetic programs passed: Lucas recurrence/Moebius quotient versus independent homogeneous cyclotomic evaluation in Z[alpha] using SymPy 1.14.0. The 44 resulting integer values agree by digest, and the repeated-power budget calculations agree by direct enumeration versus sum multiplicities for E=1..100. The finite tests support but do not prove the unbounded symbolic steps.

Unrestricted period families, small-prime arbitrary cycles, high-degree dependency and every-point positivity remain open. No numerical range already covered was repeated. No full proof, counterexample, or upstream submission is claimed.
