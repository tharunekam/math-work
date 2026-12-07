# Repeated greatest prime with at most four distinct factors

Every fixed point with at most four distinct prime factors would have greatest prime exponent one. The one-prime and two-prime cases are handled separately by the prime-power lemma and the earlier exact two-prime classification. Here is a finite reduction and an exhaustive integer computation for three and four distinct primes. This is an ordinary arithmetic result about the original decimal encoding.

Write D(t)=10^digits(t) for t>0. If the smaller prime powers are p_i^a_i, denote their product by F and their concatenation by C. For greatest prime q of exponent e, the identity reads

    F q^e = C D(q) D(e) + q D(e) + e < (C+1)D(q)D(e).

Since C+1 ≤ ∏ D(p_i)D(a_i), D(p_i)≤10p_i and D(a_i)≤10·2^(a_i−1), one has q^e < D(q)D(e)100^(k−1) at k distinct primes. Retaining one exponent instead of bounding it gives

    q^(e−1) < 10^(2k) e · a_i / p_i^(a_i−1).

The unrestricted coarse inequality without the last exponent ratio also holds. At k=4 one has q≥7. Thus e≥3 gives q≤17321 and e≤11 (7^11>12·10^8, and q^(e−1)/e grows). The previous inequality gives a_i≤30, since 49·2^30>10^8·11·31 and 2^(a−1)/a increases. At k=3 use the independently exhaustive 37-smooth search, so q≥41. Then e≤5 and all previous exponents are at most 30 by the same estimates.

For e=2, n ends in 2, excludes 5, and contains 2. Since q is odd, n≡10q+2≡0 modulo 4. Thus the first block is 2^a with a≥2 and decimal prefix A=2D(a)+a. For k=4, write the two middle factors as r^b,s^c, where r≥3 and s≥7. Since C+1≤(A+1)D(r)D(b)D(s)D(c), the bound sharpens to

    q² < D(q)·10·100²·(A+1)/2^a ≤ 575000 D(q).

At a=2 the last ratio is 23/4. It decreases up to a=9, and a≥10 satisfies (A+1)≤21a+1, whose ratio to 2^a is ≤211/1024. Consequently q<2400000 (with 7 digits, sqrt(575000·10^7)<2400000; 8 or more digits contradict q≥D(q)/10). Since q≥11 and q<10^6(A+1)/2^a, a≤24. At a=25 insert A+1=226, and above this use (21a+1)/2^a. Retaining b forces q<5750000·b/3^(b−1), so b≤15. Similarly c≥10 is impossible using 5750000·c/7^(c−1); for c=8,9 replace c in the numerator by D(c)/10=1. Thus c≤7. At k=3 the same argument with only one middle factor gives q²<5750D(q), hence q<24000.

For each surviving q,e and the preceding decimal widths and exponents, write C=tD(c)+c where c is the last smaller exponent. Since q≥7 is prime, q and 10 are coprime. The congruence

    t ≡ [−(qD(e)+e)/(D(q)D(e))−c]/D(c) modulo q^e

selects every possible integer t in its exact leading-digit interval. Digits are then decomposed in reverse order, checked for widths, prescribed exponents, ordered distinct primes, and finally the exact original integer equality. A box may be discarded when its lower product bound times q^e exceeds its decimal upper bound. All product and congruence arithmetic is integral; unsigned 128-bit C++ values suffice in the certified ranges. For the three-prime Python checker, all arithmetic uses arbitrary-precision integers.

- Four primes, e=2: 176298 terminal primes, 7586185 feasible intervals, 150148803 congruent prefixes, 1759 ordered prime parses, zero solutions.
- Four primes, e≥3: 2516526 congruent prefixes at e=3, 1275 at e=4 and 239 at e=5. Ordered prime parses 3, 2 and 0 respectively; all fail the exact equality. Higher e give empty intervals or empty global size bounds.
- Three primes with q≥41: 106 congruent prefixes, 4 ordered prime parses, zero solutions. The archived smooth-37.json excludes the rest.

To reproduce, compile four_prime_square.cpp and four_prime_tail.cpp separately with g++ -O3 -std=c++17. Run the former with 2400000, the latter with full 17321, and run python three_prime_repeated.py. The first output lines beginning MATCH would report an exact counterexample to this finite classification.
