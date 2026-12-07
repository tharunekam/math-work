# Seventh-power multipliers with one prescribed vertical row

For every natural L divisible by 7 there is an arithmetic progression of positive integers n coprime to 6 such that for all sufficiently large n in that progression, the integer n^7 2^k 3^l + 1 is composite whenever any of the following holds:

* l=L;
* k-l is one of -2,-1,0,1,2, or is 3 modulo 4;
* k and l are both divisible by 7.

The progression is in n. The same n satisfies every stated condition simultaneously. It depends on L. The original Erdős 203 question quantifies over all exponent pairs for one multiplier and remains open here.

## Replay

Run `node seventh.mjs | diff -u seventh-receipt.json -` in this directory. The script needs Node 18+ and the sibling `../fifth-cover/c4-verified.json`. The source data are the R congruences from Table 6 and the needed primitive-prime lower bounds from Table 3 of Filaseta, Juillerat and Luckner, [“Consecutive primes which are widely digitally delicate and Brier numbers”](https://people.math.sc.edu/filaseta/ConsecutiveWDDBrierNumbers.pdf). The multiplicative-order counts from Table 3 are published inputs. All subsequent coverage, overlap and supplemental-factor computations are checked by the program.

## Base row

Keep the old root seed x modulo the prime-to-6 part of its full CRT modulus M. At l=28 the fixed row of a prime p dividing M consists of the k such that 1+x^7 3^28 2^k is zero modulo p. Eight primes suffice for the overlap computation. Both their orders and their exact active residues are recomputed from the old seed.

Restrict the published 459-row R covering to integers of the form 49j+5. A congruence a modulo e contributes when gcd(e,49) divides a-5. On this progression it gives one residue of j modulo e/gcd(e,49). All resulting orders are coprime to 7. Deduplicating the result gives 309 classes which still cover every integer. Translate j to k=j+190.

Use the eight old primes wherever a fixed old congruence contains the complete new class. In the single exceptional class j=88 mod 110 set k=278+110t. For t=0 mod 3 the old prime 7 works since k=2 mod 3. For t=1 or 2 mod 3 use two distinct fresh primes of 2-order 330. Both original projected order-330 classes are already assigned old divisors. The ordinary fresh requirements now consist of 171 classes at 70 distinct orders, all coprime to 7. The final union of the eight old congruences and all 171 fresh congruences is independently checked to cover the integers.

At each fresh order e, strip the factors of e from Phi_e(2). Its remaining primes have exact 2-order e by separability of X^e-1. Their possible overlap with M divides the computed gcd. Since each primitive prime is at least e+1, the greatest integer r with (e+1)^r no larger than this gcd bounds the number of blocked distinct primes. Subtract it from the published lower bound. For orders 22,66,88,99,100 the listed extra, pairwise coprime divisors of the primitive part give enough primes outside M directly. The verifier checks divisibility and coprimality by exact arithmetic. Distinct orders have disjoint prime support.

For a fresh class k=b mod e use any assigned prime p with 2-order e. Choose u with 7u=1 mod e. Prescribe the new root modulo p as -3^(-4) 2^(-ub). Raising it to the seventh power gives -3^(-28) 2^(-b) modulo p. The root prescription is independent of any unverified seventh-power residuosity condition. CRT combines all 171 such prescriptions, the old seed on the prime-to-6 part of M, and n=1 modulo 6. All sufficiently large roots give proper divisors. The old five-diagonal construction continues to apply, and on the seventh-power grid the expression is A^7+1 with A=n 2^(k/7) 3^(l/7)>1.

## Transfer to the desired row

For fixed chosen vertical primes let P be the least common multiple of their orders of 3. The initial row statement applies to every l=28 modulo P. Given any L divisible by 7, choose a nonnegative t congruent to 28-L modulo 7P. Then 7 divides t. On all the prime-to-6 moduli used above prescribe a translated root congruent to 6^(t/7) times the old combined root, and again impose n=1 modulo 6. The new seventh-power multiplier is congruent to the old multiplier times 6^t on those moduli. Translating both exponents by t preserves the differences and sends l=L to 28 modulo P. The grid holds directly for the translated seventh power. This proof of transfer uses 7|L.
