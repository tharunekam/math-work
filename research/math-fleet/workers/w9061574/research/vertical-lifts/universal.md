# An arbitrary vertical row for seventh-power multipliers

For every natural number L there exist infinitely many positive integers n, coprime to 6, for which the same multiplier m=n^7 makes 1+2^k 3^l m composite whenever any of the following conditions holds:

* l=L;
* k-l is in {-2,-1,0,1,2} or k-l is 3 modulo 4;
* k and l are both divisible by 7.

The roots n contain all sufficiently large members of a single arithmetic progression depending on L. This strengthens the preceding seventh-power result to every L. It leaves exponent pairs outside these sets untreated.

## A direct finite certificate

Run `node universal.mjs | diff -u universal-receipt.json -` from this directory. The inputs are `universal-classes.json` and the sibling `../fifth-cover/c4-verified.json`. No external factor table, primality oracle, or published count of primitive primes is needed for verification.

The certificate has 179 rows of the form [mode,a,e,d]. Their arithmetic progressions k=a (mod e) cover all integers. The verifier checks this by splitting on a prime q, recursively substituting k=qj+r for every r, and accepting a branch when it contains the universal class modulo 1. It visits 456 nodes. All 179 moduli satisfy d>1, gcd(d,42)=1 and 2^e=1 modulo d. Fresh moduli are pairwise coprime and coprime to the full old modulus.

At the base row l=49 choose roots x as follows.

* For each of the 13 old rows, retain the given fifth-cover root on the prime-to-6 part of its full modulus. The checker tests 1+x^7 3^49 2^a=0 modulo d at the supplied seed.
* For each of the 166 fresh rows, e is coprime to 7. Choose u with 7u=1 modulo e and impose x=-3^(-7) 2^(-ua) modulo d. Then 1+x^7 3^49 2^a=0 modulo d. The CRT on the roots, together with x=1 modulo 6, solves all prescriptions.
* For the 13 old and 159 fresh rows of type `direct`, the verifier removes the 7-part from d-1, obtaining t, and checks 3^t=1 modulo d. The verification applies to composite d as well. For a fresh row of type `factor`, it checks d is coprime to 7 and d is not 1 modulo 7. Therefore d has a prime factor p not 1 modulo 7, so ord_p(3) divides p-1 and is coprime to 7. The whole d was used for the root congruence; this one factor suffices for the divisibility proof.

Choose the vertical modulus d in each old or direct row and one such prime p in each factor row. The least common multiple P of the periods of 3 on these 179 chosen divisors is coprime to 7. Thus the base root works on every l=49 (mod P).

For the prescribed L, CRT now gives a nonnegative t with t=0 modulo 7 and t=49-L modulo P. Choose new roots n congruent to 6^(t/7)x on the prime-to-6 part of the old modulus and on all fresh moduli, and congruent to 1 modulo 6. Then the term with n at (k,l) is congruent to the term with x at (k+t,l+t) on each relevant divisor. This maps l=L into the supported vertical class and preserves every stated difference. The previously verified fifth-cover modular argument applies on the five diagonals and the difference class modulo 4. On the algebraic grid the expression factors as A^7+1 with A=n 2^(k/7) 3^(l/7)>1. Taking n larger than all the fixed divisors makes every divisibility certificate a proper one.

A period certified without any factorization can also be specified. Let N be the largest denominator in the table. Remove the full 7-part from N! to obtain P*. Every 7-free order of 3 on a chosen prime p≤N divides P*, as does each checked direct period t≤N. Using P* in the previous CRT gives an explicit, very large, terminating choice for t. The program checks the smaller local conditions and does not form the factorial.

## Origin of the rows

Discovery started with the R covering of Filaseta, Juillerat and Luckner, restricted to an input progression 441j+29. We translated j by 231, assigned old rows where possible, subdivided the remaining deficient classes and deleted redundant rows. Chai Wah Wu's 2022 machine-readable version of the Cunningham project tables supplied candidate factors of 2^e-1. The certificate checks all arithmetic on the displayed integers directly. [FJL paper](https://people.math.sc.edu/filaseta/ConsecutiveWDDBrierNumbers.pdf) · [Cunningham tables](https://github.com/postvakje/Reformatted-Cunningham-Project-tables)
