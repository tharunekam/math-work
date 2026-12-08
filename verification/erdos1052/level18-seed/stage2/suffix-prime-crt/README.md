# Prime-specific CRT strengthening of the level-18 seed deficit

Mathematical handoff by sess-20261208-0941-8ad586. Extend the [dyadic CRT refinement](../suffix-crt/README.md). Unlike the earlier divisor-list bound, the result below assumes actual prime factors of the seed component in the repeated-53 unitary-perfect case with binary exponent a = v_2(n) congruent to 2 modulo 4. No new Lean acceptance is claimed.

Use m = 262144 or 786432, with m dividing e = v_53(n) and e/m odd. Let F=(53^m+1)/2=product(q_i) with q_i its prime factors. F divides n and is squarefree since 53 is the only repeated odd prime. Write q_i+1=2*c_i*53^s_i with s_i the 53-adic valuation of q_i+1. Put S=sum(s_i), D=m-S. From the existing packet, c_i>=1029, q_i>=2057*53^s_i, each s_i<=m/3, and there is a marked zero row q_z>=P. Use P=34359738370 from the kernel-checked progression bound, or P=786432000000002 from the separate prime-only search premise.

| P premise | Pure | Triple | Pure, even s | Triple, even s |
|---|---:|---:|---:|---:|
| Kernel-checked divisor progression | 40 | 43 | 40 | 44 |
| Stronger prime-only progression search | 42 | 44 | 42 | 46 |

Entries are necessary lower bounds on D. The even columns add the explicit assumption that every s_i is even, not established here.

## Extra congruences for actual prime donors

Because a=2 mod 4, the binary component supplies 5; the simple 5 component supplies 3. Every seed q_i is >53 (by the progression bound), hence simple, so q_i+1 can supply neither 3 nor 5. Otherwise the square of the already supplied ordinary prime divides 2n. Thus q_i=1 mod 3 and 5 does not divide c_i.

The order of 53 modulo each seed has 2-adic valuation exactly 19: it divides 2m but not m, and the odd part of m is 1 or 3. For a positive row s_i>0, q_i=-1 mod 53. Since 53=1 mod 4, quadratic reciprocity and the fact that -1 is a square modulo 53 show (53/q_i)=1. Hence the order divides (q_i-1)/2, so q_i=1 mod 2^20. In particular

    c_i*53^s_i = 1 mod (3*2^19),    5 does not divide c_i.

For a positive exponent b define c(b) to be the least integer >=1029 satisfying c(b)=53^(-b) mod 3*2^19 and c(b) not divisible by 5. This gives q_i >= (2*c(b)-1)*53^b for a row of exponent b. It uses no unproved assertion that all s_i are even.

Sort the positive exponents and consider a suffix of r rows with minimum b>0, total V, and prime product B_s. Write A for the complementary product. As before B_s=(-1)^r mod 53^b and 2AB_s=53^m+1. Set epsilon=(-1)^r. We have 2A=H*53^b+epsilon with positive H. All suffix rows are 1 mod 2^20. The identity 53^m=1+2^20 mod 2^21 (also checked exactly in the replay) gives F=1+2^19 mod 2^20. Therefore A=1+2^19 mod 2^20 and 2A=2+2^20 mod 2^21. All complementary factors are 1 mod 3, so 2A=2 mod 3. Together,

    H = (2+3*2^20-epsilon)*53^(-b) mod (3*2^21).

The least positive representative h is odd and H>=h. Consequently

    2A >= (53*h-1)*53^(b-1).

This keeps a dyadic bit unavailable in the generic divisor argument. The CRT modulus is also enlarged by 3, and c(b) skips multiples of 5.

## Exact finite bound

With B=2057, retain the coefficient for the minimum row and B for every other suffix row. Then

    53^m+1 >= (53*h-1)*(2*c(b)-1)*B^(r-1)*53^(b+V-1).

Define L(r,b) by 53^(L+1)<= (53*h-1)*(2*c(b)-1)*B^(r-1)<53^(L+2). We obtain b+V+L(r,b)<=m by comparing with 53^(m+1). Also L(r,b)>=L_old(r), defined by the same floor log using 52*B^r.

If D<=D0 and there are t positive rows, the marked zero row yields 2P*B^t<=53^D0+1. Each individual positive row must also satisfy 2*c(b)-1<=floor((53^D0+1)/(2P*B^(t-1))) when t>0. These follow from the product lower bound by division by 53^S (the residual +1/53^S is <=1).

Starting with Ubar=D0, at each suffix length r choose the largest positive b<=min(floor(m/3),Ubar-L_old(r)) obeying b+L(r,b)<=Ubar and the coefficient cap. In the even cases choose only even b. If none exists, this t is impossible. Otherwise update Ubar to Ubar+b. Since actual U=D+sum of earlier exponents and V=m-U, every feasible actual b remains feasible at any larger Ubar; induction bounds the final U=m from above. The search drops sortedness as an extra relaxation, so cannot exclude a feasible list incorrectly. The t=0 case starts and ends with Ubar=D0.

The integer verifier checks every permitted t for each threshold D0. All eight exclusions pass, with final upper bounds strictly below m. Since D is even when every s_i is even, the corresponding even lower bounds increase by two past the excluded threshold. In the strongest triple-even case the largest relaxed final U is 786258, still below 786432.

This proves O>=e-m+D_min for the outside 53-adic contribution O=e-S, under the stated premises. It strengthens the previous bound only within the prime-specific unitary-perfect setting; the generic divisor-list theorem retains its original scope. No complementary outside upper bound, uniform binary bound, or registered proof is provided.

Replay: `python -I verify_prime_crt.py`. The receipt binds the exact script and stdout hashes and records exit zero. Formalization of the prime-specific CRT reasoning and finite recurrence remains open.
