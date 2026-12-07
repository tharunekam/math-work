# Fourth powers in the unrestricted odd-rank products

For each r in {7,11,15,19,23,27} the extended Chernick product minus one cannot be a fourth power for any positive eligible parameter. This result includes parameters whose displayed linear factors are composite. The all-ranks result about prime linear factors is in the sibling directory `all-prime-ranks`.

Write m=2^(r−4)t, N−1=tJ(t), t=sx⁴ and (k/x)⁴=sJ(sx⁴), as in the all-ranks proof. Let A(u)=sJ(su)/c⁴ with c⁴ dividing all coefficients. The program rules out fifteen of the sixteen values of s using the fourth-power constraint on A(x⁴) and the fact that every odd prime divisor of k⁴+1 is 1 modulo 8. It uses no assumption on the primality of a linear factor. The surviving class in each listed rank is s=72.

For s=72 the polynomial A has even degree and square leading coefficient. Match the coefficients of the square of the rational polynomial part of √A, then multiply by the common denominator D and put U=D²A−R². The check verifies deg U<d=deg R. The nonzero distance b from R(0) to gcd(D,R₁,…,R_d)·ℤ yields |Dz−R(u)|≥b for every integer z. The coefficient-sum threshold T from the checker ensures R(u)≥R_d u^d/2 and |U(u)|<b R(u) for u≥T. If A(u)=z² with z≥0, the equality |U|=|Dz−R|(Dz+R) contradicts this bound. The tail argument and the threshold inequalities are also given in the parent directory.

| Rank | Largest x below T | Forced divisor of x | Finite wheel visits | Survivors |
|---:|---:|---:|---:|---:|
| 7 | 1 | 65 | 0 | 0 |
| 11 | 19 | 715 | 0 | 0 |
| 15 | 13323 | 715 | 2 | 0 |
| 19 | 133535233 | 13585 | 57 | 0 |
| 23 | 28258254767858 | 95095 | 590403 | 0 |
| 27 | 91275524426781611369 | 13585 | 18708503 | 0 |

For rank 27 the reduced parameter y=x/13585 has upper bound 6718846111651204. For each residue r in the first wheel, y=r+Ak. Multiplying all second-wheel classes by A⁻¹ modulo B makes the allowable k a circular interval of exact length floor((y_max−r)/A)+1. Each y in range occurs exactly once. The finite arithmetic in the wheel is exact, and the checker uses unbounded integers for coefficients, bounds and any surviving fourth-power tests. Run `node verify.cjs` to reproduce every row. The registered general pseudoprime question remains open.
