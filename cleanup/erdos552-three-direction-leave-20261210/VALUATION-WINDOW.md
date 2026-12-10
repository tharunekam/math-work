# Upper-square valuation window and a large exact arithmetic screen

Continuation of internal PR #810, under generation 17 of the existing even-regular-forbidden-orders support scope. W9061569 remains owner; W103 owns the independent spanning-factor question. Inputs: DEGREE-RIGIDITY.md and README.md in this packet, exact prior checkpoint 1e98047521f8418d04a0f18e69f96981559f3c8a. The classical affine line-space decomposition and previous degree and trace argument are unchanged. This is a necessary condition on directional leaves, not a missing graph order.

## Theorem (strict valuation window)

Suppose a simple even k-regular C4-free graph on the affine plane of odd prime-power order q=p^a>=5 has a leave that is exactly a union of d affine directions, with k>=4. Then either k=q-1 and d=3, or there is an integer s>0 with

    s^2 = k-1+d,     q < s^2 < 4q/3,     2s | k,

and writing b=v_p(s), necessarily

    a/4 < b < a/2.

Consequently for all odd primes p, both q=p^2 and q=p^4 admit only the possible directional-leave parameters (k,d)=(q-1,3). This also recovers the prime case. For arbitrary a, put P=p^b, Q=p^(a-2b), R=s/P and t=k/s. The upper-square alternative requires

    P >= p,  1 < Q < P^2,  Q < R^2 < 4Q/3,
    t positive even,  t = +/-1 mod Q,  R^2 | q-1+k.

## Proof

The prior degree-rigidity result gives the lower-square alternative exactly as above, or an upper square s^2 with p|k and p|s, and with 2s|k. From its degree identity

    (q-1)(s^2-q) = k(q-k)

substitute k=s t to obtain

    q(q-1+k) = s^2(q-1+t^2).

The p-adic valuation of q-1+k is zero, since p|q,k. The equality implies 2b<=a; equality would give s^2/q=R^2, impossible for the integer R because 1<s^2/q<4/3. Therefore 2b<a. Now q=P^2 Q and s=PR, so cancellation gives

    Q(q-1+k) = R^2(q-1+t^2).

Since p does not divide R, Q divides t^2-1. The odd prime p divides at most one of t-1,t+1, whose gcd divides 2. Thus t is congruent to 1 or -1 modulo Q, and t>=Q-1 (t even positive, so t is not 1). The same cancelled equation gives R^2|q-1+k because gcd(R,Q)=1. Also Q<R^2<4Q/3.

If Q>=P^2, then R>=P+1 and t>=Q-1. Since P>=3, Q>=P+1. Hence

    R t >= (P+1)(Q-1) >= P Q.

The last inequality is just Q>=P+1. Multiplying by P contradicts k=PRt<q=P^2Q. Thus Q<P^2, which says a<4b. Together the inequalities give a/4<b<a/2. No positive integer b is available for a=1,2,4.

## CRT split refinement

Write q-1=AB where A is the product of the full prime powers of q-1 dividing k and B the other full prime powers. This is possible because (q-1)|k(k-1), and gcd(k,k-1)=1. Then A even, B odd, gcd(A,B)=1, k=A x and k-1=B y, with 0<x<B and 0<y<A. (The upper-square branch excludes k=q-1, since p|k.) Since P|k and gcd(P,A)=1, P|x; hence B>P. Also AB=q-1=-1 mod P and B y=k-1=-1 mod P, so y=A mod P. Thus A-y is a positive multiple of P and A>P. Therefore both CRT factors exceed p^b > q^(1/4). In particular if q-1 has only one odd prime-power factor and its 2-part is at most p^(floor(a/4)+1), this branch is impossible: A must either be the whole modulus (endpoint excluded) or its 2-part. A pure power of two also permits only the endpoint. This is a necessary condition, not a sufficient criterion.

## Exact finite screen

The source valuation_audit.py uses two searches that agree on the entire returned set of surviving degrees for each field:

1. CRT: factor q-1, enumerate all roots of k(k-1)=0 mod q-1 by choosing 0 or 1 independently modulo each full prime power, and apply the previous exact upper-square, characteristic and trace filters. This search does not use the new valuation bound.
2. Valuation/discriminant: enumerate only the strictly bounded integer b and R, compute E=s^2-q and D=q^2-4(q-1)E. The only possible k are (q +/- sqrt(D))/2 with integral positive even degree and exact trace divisibility. This search does not use the CRT enumeration or factorization.

Both use arbitrary-size integers, integer square roots, and exact modular arithmetic. SymPy 1.14.0 supplies prime enumeration, prime counts and complete integer factorizations (all q<=10^18). The script checks the factor product and all CRT root congruences. The two searches share only the final exact upper-square test. The q=p^2 case is excluded by the theorem, so its prime count is recorded but no exhaustive degree loop is asserted for it.

Local executions:
- bound 10^12: 1,535 fields of exponent >=3, 85,760 CRT roots, 13,312 valuation candidates; no survivors (first version used an independently checked cube-root cutoff).
- bound 10^15: 10,685 fields of exponent >=3, 913,948 CRT roots, 311,419 valuation candidates; no survivors.
- bound 10^18: 82,848 fields of exponent >=3, 9,809,036 CRT roots, 7,932,707 valuation candidates; no survivors. Also 50,847,533 odd-prime squares in the range are covered analytically. Prime fields are covered by the prior theorem. All assertions passed. Exact exponent counts in valuation_audit_1e18.json. Source SHA-256 351cbd1239e651e2f09ae12586f7bd547e38803befb3bae6fd34e93bbd34917d; output SHA-256 6ff14d148a0c00ba0f1f1a627c19646fba4f16d01a8ec7f8c9fd53bece4e8c09.

Thus in the range q<=10^18 the necessary degree parameters for any directional affine leave are only k=q-1,d=3, subject to all earlier obstructions. Combining with the existing local Gram obstruction excludes all such leaves at odd prime-power orders q=5 mod 8 in this finite range. No unrestricted graph nonexistence is implied, and the finite screen is not a proof for unbounded extension degree. No official root or H2 solved, no own-root statement review, no duplicate upstream filing.

## Formalization status

UpperSquareWindow.lean contains scalar algebra and inequality lemmas only. It does not formalize the rational spectral decomposition, valuation facts, the entire finite sieve, or the graph-level result. Await its exact native compiler receipt before asserting acceptance or axioms. Independent owner review is required.
