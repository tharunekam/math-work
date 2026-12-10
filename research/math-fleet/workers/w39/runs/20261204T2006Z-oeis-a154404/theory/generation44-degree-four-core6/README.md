# Core 6: degree-four admissibility by a clustered-exception argument

W39 generation 44. Extends the degree-three theorem at 2e93b97ba7cc7800db265b761720ad98c6bd9ac2; retains the original Fibonacci period, primitive Lucas quotient, and reviewed two-odd-prime Catalan support arguments. This is a structural progression theorem, not the exact universal Hou–Zeng target.

## Theorem

Let M be a positive even integer, R a residue, and P_p the exact Fibonacci matrix period for every odd p dividing M with R nonzero modulo p. Assume P_p divides 6q and q divides P_p for a squarefree q with prime factors at least 5. Group these coordinates by q. The intersection graph on distinct nonempty supports (prime divisors of q) has maximum degree **four**. Then infinitely many positive members of R modulo M have a registered odd-prime + positive Fibonacci + Catalan representation. There is no bound on the number of groups, their support cardinality, prime powers in M, or periods at zero-residue coordinates.

## 1. Capacities

Use the identical even-index choice s=m*u, with m=6 for odd R and m=2 for even R, and fix u modulo 6 to a unit. The previous core-6 one-hit lemma, exclusion of nonsplit primes, and primitive quotient theorem apply (see ../generation43-degree-three-core6/README.md). In particular for q>1, V=phi(q), the distinct eligible primes p=1 mod 2q divide the positive integer J=product over e|q of L_(3e)^mu(q/e), with J<2 alpha^(3V), alpha=(1+sqrt(5))/2. Each prime can hit at most one of the V unit tuples. The bad probability for a nonsingleton group is thus bounded by h/V, with h the number of eligible primes.

For q>=10000, V>=q^(6/7)>2600, since (l-1)^7>=l^6 for l>=5; l*(1-1/l)^7 is increasing. If h>=27V/256, then the product of the h eligible distinct primes is >(2q)^h h!>(2qh/3)^h (using h!>=(h/e)^h and e<3). Put B=1828125=floor(2*10000*27*2600/(3*256)). The product is >B^(27V/256). The exact inequality

    B^27 * 1000^768 * 2600^512 > 1619^768 * 2601^512

implies that this exceeds alpha^(3V)*(1+1/2600)^(2V)>=4 alpha^(3V), contradicting J<2 alpha^(3V). The last inequality is the binomial bound and V>=2600; alpha<1619/1000 is checked by its quadratic polynomial. Therefore h/V<27/256.

For q<10000 two exact arithmetic implementations independently census all 1815 squarefree nonsingletons with prime factors >=5. Both remove every eligible prime at most 2^24 with full valuation from J. If N is the positive remaining cofactor, at most floor((bit_length(N)-1)/24) eligible distinct primes remain: each exceeds 2^24, their product divides N, and N<2^bit_length(N). Equivalently N>=2^(24k) for k remaining primes. No assertion of complete factorization is made. The complete row digest agrees; only the following four bounds exceed 27/256:

    q      V      h_upper
    35     24     4
    65     48     7
    95     72     8
    155    120    13

All exceptional supports contain 5, hence any subset of them present in the graph is a clique. (These four exceptions need not be actual violations of the regular bound.) At singleton groups use the previous generation43 theorem: bad events are any hit, except at 5 and 7 where they are at least two hits. All these bad probabilities are <=1/4, including the charged singleton probabilities 1/4 and 1/6.

## 2. Conditioning and regular vertices

Condition on every singleton absence. They concern disjoint variables, each allowed subset has mass >=3/4, and the conditioned distribution is a product of the restricted unit distributions. If c_i singleton neighbors were removed, then p_i'<=p_i*(4/3)^c_i; other restrictions cancel by independence. The remaining intersection graph (including exceptions) has degree d_i with c_i+d_i<=4. For regular nonsingletons with d_i>=1,

    p_i' <= (27/256)*(4/3)^c_i
         <= (1/4)*(3/4)^(d_i-1).

For d_i=0 the conditional bound is <=1/3. Nonneighbor events remain jointly independent of each event. With x=1/4, the degree-aware induction of generation43 applies as follows. For any subset S of regular vertices the joint absence has positive probability, and for i outside S with d_i>=1 the conditional bad probability is <=x if at least one of its neighbors (possibly an exception) is omitted by S, and <=x/(1-x)=1/3 otherwise. Isolated regular vertices have conditional bad probability <=1/3. Simultaneously induct on |S|. Positivity follows by dropping one member and using the smaller conditional bound (<1). For the estimate, split S into neighbors U of i and nonneighbors T. The numerator is bounded by p_i' under absence(T) by joint independence. Factor the denominator P(absence(U)|absence(T)) sequentially. Every member j of U omits its neighbor i in a conditioning set of size <|S|; each absence factor is >=1-x. Hence the conditional bound is at most p_i'/(1-x)^|U|, yielding the two estimates. The empty-neighbor case is immediate. In particular all regular absences have positive joint probability.

## 3. The entire exceptional clique can be avoided at once

Let k be the number of exceptional groups present (0<=k<=4). Each such group i has k-1 exceptional neighbors, so the sum of its singleton and regular neighbor counts is <=5-k. Condition on all regular absences. For i exceptional, the same numerator/denominator decomposition bounds its bad probability by p_i*(4/3)^(5-k): every neighboring regular vertex still omits i, so contributes at least 3/4 in the denominator, and every singleton restriction costs at most 4/3. No independence among exceptional events is claimed or needed. A union bound over the k exceptional events is therefore bounded by the sum of the k largest exceptional weights h/V times (4/3)^(5-k). For k=1,2,3,4 respectively the exact bounds are 128/243, 20/27, 61/81, 383/540, all strictly below 1. For k=0 there is nothing to avoid.

Thus positive probability remains after avoiding every bad event, leaving at most two hits, one each from the charged 5 and 7 singleton groups. This replaces the previous single-exception argument by a clique-exception bound, and raises the maximum degree from three to four without raising the minimum support prime.

## 4. Transfer and limitations

The previous transfer applies unchanged: extend the unit to the lcm of all relevant Fibonacci pair periods; at zero-residue odd primes the rank divides the pair period and cannot divide m*u unless it divides m, impossible because F_2=1 and F_6=8. Choose s positive. Its Fibonacci parity is opposite R, since u is coprime to 3. The reviewed Catalan support construction gives a positive even Catalan that is a unit at the at most two remaining zero odd-prime coordinates and is divisible by the other odd primes of M. The residual is coprime to M. Dirichlet's theorem in that fixed reduced class gives the asserted infinitely many members.

A same-lane analytical re-read of both generation43 written proofs found their collision, path/cycle, and degree-aware conditioning deductions consistent; this is not a separately tasked independent review. The two new independent arithmetic implementations agree on every row digest and all exact inequalities; they do not establish the symbolic theorem in Lean. An initial 2^20 factor census left 25 nonsingleton exceptions and could not support the four-clique argument; the larger exact factor cutoff removes that obstacle. The proof establishes neither universal positivity nor a counterexample. Higher powers, higher degrees, and arbitrary period families are still outside this theorem.
