# Further necessary divisibility of Proth-prime exponents

Assume the signed-base limits of A392775 all equal 4. For the primes p=3·2^a+1, the valuations of a at 2, 5, 13 and 29 must each tend to infinity as p tends to infinity in the prime family. Combined with the first lifting theorem, this holds for every prime through 13 and also for 19, 23 and 29. Infinitely many Proth primes with any one of these valuations bounded would therefore give a fixed signed base whose limit fails.

Use the finite divisor M from README.md and the consequence that (p/T)=1 eventually for each fixed positive odd modulus T. Suppose M divides a and put b=a/M.

## The factor two

The seed M is divisible by 12. If b is odd choose h=1 or 3 so hb=−1 modulo 4. Put m=M/h, X=2^m, T=X²+1. Then X⁴=1 modulo T and 2^a=X^(hb)=X^(-1) modulo T. Consequently (p/T)=((X+3)/T) since (X/T)=1. Here T=1 modulo 8. Reciprocity and T=10 modulo X+3 give (p/T)=(10/(X+3)). Since 4 divides m, X+3=4 modulo 5, giving (5/(X+3))=1. Since X+3=3 modulo 8, the factor (2/(X+3)) is −1. This is impossible for sufficiently large p, so 2M divides a. The hypotheses on M persist on doubling. In fact the four test primes giving the initial 60-divisibility in README.md suffice to start this entire argument.

## Primes equal to five modulo eight

Let ℓ be such a prime and put H=(3^ℓ+1)/4, which is 5 modulo 8. Suppose one can choose a positive representative h for every nonzero residue modulo ℓ with 2h dividing M, m=M/(2h)≥3, and 2^m=1 modulo H. The accompanying integer checker verifies these conditions for ℓ=5,13,29 at the recorded seed. At 29 the residue 16 uses h=45.

If b is nonzero modulo ℓ, choose h with hb=(ℓ−1)/2 modulo ℓ. Put Y=2^m and T=(Y^ℓ+1)/(Y+1), a positive odd integer equal to 1 modulo 8. One has Y^ℓ=−1 modulo T, and 2^a=Y^(2hb)=−Y^(-1) modulo T. It follows that (p/T)=((Y−3)/T). Since T=1 modulo 4, quadratic reciprocity and reduction of T at Y=3 give (T/(Y−3))=(H/(Y−3)). Now Y−3=1 modulo 4 and equals −2 modulo H. Thus (p/T)=(−2/H)=−1. This contradicts eventual positivity for the finite collection of T. On replacing M by ℓM, the same h representatives satisfy every seed condition, so the argument iterates to all powers.

Run `node verify-extra.js` here to check every seed and all six indicated sample Jacobi calculations. The result is conditional on the registered limits. The unrestricted conjecture remains open.
