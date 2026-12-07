# Arbitrarily many consecutive dyadic windows forced by primality

Assume only that D_3(2^a) is prime for all large a. For every positive r there is an arithmetic progression of starting exponents tending to infinity such that all r consecutive open intervals

    (4·2^(a+i), 8·2^(a+i)),         0 ≤ i < r,

contain a safe prime. In particular the safe primes have runs of arbitrarily many consecutive gaps with ratio below four. Their successive ratios have lower limit at most two. This conclusion needs neither the ordinary limit assertion nor any prime-distribution estimate. The same argument applies to any fixed admissible signed base under its own dyadic primality assertion.

For any A≥15 form the finite list of odd positive integers at n=2^A given by the twelve numbers b·2^(A+j)+1 from the table in README.md, the four numbers 8n−d for d=3,11,19,27, and the two numbers 4n−5,4n−1. Every member is greater than one. For each number choose any prime factor f. Fix r and do this simultaneously for A=15,…,14+r. Let P be the least common multiple of the multiplicative orders of 2 modulo all the chosen primes. Raising the initial exponent 15 by tP preserves every recorded divisibility, including those with negative j. Once t is positive all the tested integers have strictly increased, so the chosen factors are proper even if the seed value was initially prime. This proves simultaneous compositeness at every position of the block. Arbitrarily many blocks can be taken disjoint by increasing t.

The order argument of README.md works at every dyadic exponent ≥15 until the fixed-divisor table is applied. On the new progression the simultaneous compositeness excludes all nonsafe alternatives. A remaining prime D satisfies 4n−5 ≤ D < 8n and D ≡ 3 modulo 4. The two additional fixed divisors exclude the only possibilities at or below 4n. Therefore one such D lies in each open interval and the r chosen safe primes are distinct.

Write these safe primes as s_0<⋯<s_(r−1), one per interval. Each ratio s_(i+1)/s_i is less than four, and s_(r−1)/s_0 < 2^r. Inserting all other safe primes between these endpoints only reduces the largest gap ratio, yielding at least r−1 consecutive actual safe-prime gaps with ratio below four. At least one actual ratio is less than 2^(r/(r−1)) for r≥2. Since the starting exponent can be arbitrarily large and r can be arbitrarily large, the claimed lower limit follows.

More generally this argument gives lower bounds on the number of safe primes in multiplicative intervals at arbitrarily large heights. For each r there are infinitely many dyadic X for which (X,2^r X) contains at least r safe primes. This is conditional on the dyadic primality hypothesis.
