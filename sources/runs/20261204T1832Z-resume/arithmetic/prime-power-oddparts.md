# Prime-power odd parts, exponent counting, and the remaining obstruction

Consider 4φ(m)−3m=1 with 4φ(m)=2^T ℓ^b, ℓ an odd prime and b≥1. We prove that ℓ≤2^34, and that, for each fixed ε>0, the actual root weight W(m)=1/log²(8φ(m)) is summable over the union of the following two classes:

    gcd(T,b) ≥ (log log m)^(1/2+ε),                                  (1)
    min(T,b) ≤ max(T,b)/(log max(T,b))^(1+ε).                        (2)

It suffices to impose the tests for large m. Neither imposes any upper bound on z=ℓ^b. The complete-power restriction 3m+1=V^d, V≤d^(2−ε), is treated independently in e183585c4184fba577dce0a18902d4804c7c7895 without assuming the odd part is a prime power.

## Only finitely many odd prime bases

The defining equation implies that m is squarefree and coprime to 6. Factor m as F times its non-Fermat part, with F the product of primes for which p−1 is a power of two. All these primes occur among F_j=2^(2^j)+1, j≥1, and F₅ is unavailable since 2^32+1=641·6700417. The finite identity ∏_(j=1)^N (1+2^(−2^j))=(1−2^(−2^(N+1)))/(1−2^(−2)) gives the infinite product 4/3. Omitting F₅ consequently gives

    φ(F)/F ≥ (3/4)(1+2^(−32)).

Every non-Fermat p|m has p=1+2^a ℓ^e with a,e≥1. Distinct p correspond to distinct pairs. Therefore the sum of their reciprocals is less than ∑_(a,e≥1) 2^(−a)ℓ^(−e)=1/(ℓ−1). By ∏(1−u_i)≥1−∑u_i we have φ(m)/m≥(3/4)(1+2^(−32))(1−1/(ℓ−1)). If ℓ>2^34 then 1/(ℓ−1)≤2^(−34); this lower bound exceeds (3/4)(1+2^(−33)). But φ(m)/m=3/4+1/(4m) then forces m<2^33/3, contradicting ℓ≤φ(m)≤m. This proves ℓ≤2^34 for every solution, without a bound on b or the number of non-Fermat factors.

## Counting exponent pairs

Fix one of the finitely many ℓ and use dyadic J=2^j with J≤max(T,b)<2J. Since log(3m+1)=T log 2+b log ℓ, log m is comparable to J on sufficiently large blocks and log log m=log J+O(1). Also W(m)≪J^(−2). Each pair determines at most one m.

For (1) let d=gcd(T,b) and V=2^(T/d)ℓ^(b/d). Then 3m+1=V^d. The elementary prime-divisor witness in e183585c4184fba577dce0a18902d4804c7c7895 gives rad(d)|V; for d=1 this is automatic. Hence d=2^iℓ^t for integers i,t≥0. For Y≥2 the interval [Y,2Y) contains O(1+log Y) such numbers: after any of the O(1+log Y) choices for t, the dyadic bound on 2^iℓ^t allows at most two i. Summing this estimate on [2^h y,2^(h+1)y) gives

    ∑_(d≥y, d=2^iℓ^t) d^(−2) ≪ (1+log y)/y²,       y≥2.

Condition (1) gives d≥y=c_ε(log J)^(1/2+ε) for large J. For every such d, the number of positive T,b<2J both divisible by d is at most (2J/d)². Overcounting common divisors gives a block weight O((1+log log J)/(log J)^(1+2ε)). For J=2^j this is summable over j. For (2), the smaller coordinate is O(J/(log J)^(1+ε)) and the larger one is below 2J. Thus there are O(J²/(log J)^(1+ε)) pairs on the block, even without testing divisibility or any primality. Multiplying by O(J^(−2)) and summing over J=2^j again converges. A finite sum over ℓ proves both statements. The exponent-radical argument is established here only at defect one.

## What is still needed

Even for prime-power z, the remaining regime includes comparable T,b with bounded gcd. The established size bounds, the two-coordinate count, and rad(gcd(T,b))|2ℓ are compatible by themselves with divergent weight. To see the counting obstruction explicitly, fix ℓ=7 and take pairs J≤T,b<2J with T≡2 mod 6, b≡3 mod 6 and gcd(T,b)=1. They give integers m=(2^T7^b−1)/3 coprime to 6: modulo 9 the numerator before subtracting 1 is 4. The pairs give distinct m by unique factorization. There are ≫J² pairs on every large block. Indeed the two residue classes have J²/36+O(J) pairs before requiring coprimality; shared primes must be ≥5. For each such p≤2J there are at most (J/(6p)+1)² pairs sharing p. Their union costs at most (J²/36)∑_(n≥5)1/n²+O(J log J+J), where the displayed sum is at most 1/4. The sum of 1/log²(2(3m+1)) over these *candidate* integers diverges because each dyadic block costs a positive constant. No assertion is made that these candidates are squarefree or solve the totient equation. This demonstrates why a pure exponent-pair count with these restrictions cannot settle even this prime-power case.

For true solutions in this candidate parameterization, every prime p|m must have p−1 supported on {2,7}, and the product of their p−1 must equal (3m+1)/4. A possible counting approach would exploit the first restriction by sieving the two exponent variables for divisibility of 2^T7^b−1 by primes with an inadmissible p−1. The tests are simultaneous conditions in the multiplicative orders of 2 and 7; no independence or equidistribution estimate sufficient for this sieve is established here. For arbitrary odd parts with several prime factors even the two-variable parameter count is unavailable. More precisely, if N_j counts unrestricted true defect-one solutions with 2^j≤log(3m+1)<2^(j+1), their weighted series converges exactly when ∑_j 4^(−j)N_j converges. A bound N_j≪4^j/(1+j)^(1+δ) for any δ>0 would suffice. None of these results proves such a bound. The other defects and real centres also remain in the full Erdős problem.

All arguments are on paper. The finite Fermat product, missing composite factor and radical-of-exponent witness suffice; no estimate for primes in growing affine or exponential progressions is used.
