# Sharper secondary valuation bounds for each fixed layer

Let A=(13313^64+1)/2, B=(39937^64+1)/2 and C=(2^3328+1)/((2^256+1)13313·39937). If q is any prime divisor of the indicated layer N and t is any positive divisor of q+1, the calculation below gives v₂(t+1)≤427, 475 and 1508 respectively, strengthening the preceding bounds 438, 490 and 1523. It uses the known orders to give q≡1 modulo b, where b=128,128,1024 respectively. The final b uses the power-of-two part of the stronger known residue q≡1 mod 13312.

To exclude a fixed m, put M=2^m and assume M|(t+1). Write t=Mk−1, N=pq and q+1=dt. Because M is a multiple of b we have t≡−1 mod b, d≡−2 mod b, and hence d≥d₀=b−2. Also p≡N mod b. Define z=p(d+1). The identities N=p(dt−1) and N+z=pd(t+1) show z≡−N mod M. Its least positive residue u=M−(N mod M) therefore satisfies z≥u.

Multiplying out gives d₀z(t−1)≤(d₀+1)N. The difference after division by p is (d−d₀)t+d₀d−1, which is nonnegative. Thus k≤floor(((d₀+1)N+2d₀u)/(d₀uM)). For each such k, p≤floor(N/(d₀t−1)) and p≡−N mod t. Put c=(−N mod t) in [0,t), and write p=c+jt. Because t≡−1 mod b and p≡N mod b, the possible j have one residue j≡c−N mod b. Enumerate just these positive cofactors up to the bound, checking p|N, q≡1 mod b and t|(q+1) exactly. Any loss at a presumed solution would violate one of the established divisibility identities. The argument does not require a primality test for t.

| Source | Excluded exponent m | Multipliers k | k admitting a candidate p | Exact cofactor divisions | Compatible pairs |
|---|---:|---:|---:|---:|---:|
| A | 428 | 85074388 | 14 | 94 | 0 |
| B | 476 | 51026105 | 102 | 4123 | 0 |
| C | 1509 | 83199378 | 14 | 57 | 0 |

The independent small-number test exhaustively enumerates every odd N from 3 to 1099, b in {8,16} and m in {4,5,6}. All 3,294 input triples agree with the direct divisor-pair enumeration, including all 64 positive hits. Run `node replay-dyadic-cofactor-survey.cjs` for this comparison and the three exact fixed-layer checks.
