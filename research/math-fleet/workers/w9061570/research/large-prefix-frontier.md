# Largest exponent one with a cofactor through one trillion

Set d=F−10 and let C be the original prime/exponent encoding of the smaller cofactor F. An allowed greatest prime q of L digits must satisfy dq=10C·10^L+1. Thus 10C<d≤100C and gcd(10C,d)=1. In particular F is coprime to 10.

If F has k distinct prime factors and rad(F) denotes their product, its decimal encoding is at least 10^k rad(F). To see this, the first block pD(a)+a exceeds 10p, and appending each further block multiplies the preceding number by D(p)D(a)≥10p. Therefore F/rad(F)>10^(k+1). Write F=UV, where U consists of the repeated prime powers and V is squarefree and coprime to U. Then F/rad(F)=U/rad(U). Every powerful U uniquely equals A²B³ with B squarefree by taking b=1 for odd prime exponents and zero for even. Enumerating these seeds and appending increasing distinct singleton primes while the excess bound is still possible visits every valid cofactor. The first seed that permits an extra singleton is 6561, independently checked by integer factorization for all smaller seeds.

For each F, short_progressions.cpp tests every integer 1≤L≤K using meet-in-the-middle powers of ten. It stores (10C)10^j and compares with −10^(−ib) modulo d for b=floor(sqrt(K))+1, preserving collisions. On matching it checks the full modular identity again. Independently, Python verifies every reported q's integrality, decimal width and certified proper divisor without constructing its decimal string.

| Coefficient interval F | Tested valid prefixes | Tested terminal digits | Integral candidates | Proper divisors |
| --- | ---: | ---: | ---: | --- |
| 100000000 < F ≤ 10000000000 | 250784 | 1–10000 | 1 | 17 |
| 10000000000 < F ≤ 100000000000 | 1848282 | 1–10000 | 1 | 13 |
| 100000000000 < F ≤ 1000000000000 | 15562990 | 1–2000 | 0 | — |

For the independent boundary test, the powerful-seed enumerator reproduces all 4805 earlier cofactor rows through 100000000. The meet-in-the-middle procedure on these reproduces the 32 known candidate lengths through 5000. The largest run visits 587509 powerful seeds and tests 72831871 size-permitted candidates, of which 17666861 pass the exact prefix conditions.
