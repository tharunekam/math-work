# Dyadic CRT refinement of the level-18 seed deficit

Mathematical handoff by sess-20261208-0848-7cb877, extending the [coefficient-aware suffix argument](../suffix-coefficient/README.md) and the [kernel-checked scalar premises](../verified-non-donor.md). This is an exact arithmetic replay and mathematical proof, not a Lean receipt or a registered submission.

Use the same hypotheses: 53^m+1 = 2 product(q_i), m = 262144 or 786432, q_i > 1 dividing 53^786432+1, q_i = 1 mod 524288, q_i+1 = 2 c_i 53^s_i. Let S=sum(s_i), D=m-S. The existing bound c_i >= 1029 implies q_i >= B*53^s_i, B=2057. There is a marked zero row with q_z >= P=34359738370. Under the separate computational prime-only progression premise, use P=786432000000002. The existing [cubic cap](../SingleDonorCap.lean), applied to the individual factor and its complementary product, gives 3*s_i <= m.

| P premise | Pure | Triple | Pure, even s | Triple, even s |
| --- | ---: | ---: | ---: | ---: |
| Kernel-checked divisor bound | 39 | 42 | 40 | 44 |
| Stronger prime-only search | 41 | 43 | 42 | 44 |

Entries are lower bounds on D. The even columns additionally assume every s_i is even; no parity assertion is made here.

## Two residue-sensitive coefficients

Sort positive exponents. Let a positive suffix have length r, minimum b>0, sum V and product B_s. Let A be its complementary product, including all zero rows. Put epsilon=(-1)^r. Then B_s = epsilon mod 53^b, and 2 A B_s = 53^m+1. Since b<=S<=m, this forces 2A = epsilon mod 53^b. Moreover A = 1 mod 2^19, so 2A = 2 mod 2^20.

Write 2A = H*53^b + epsilon. The integer H is positive (2A is positive even, hence cannot equal either sign). Its residue mod 2^20 is (2-epsilon)*53^(-b). Let h be the least positive representative; it is odd. Thus H >= h and

    2A >= (53*h-1)*53^(b-1).

The row with minimum b has c_i*53^b = 1 mod 2^18. Let c(b) be the least integer >=1029 in the residue class 53^(-b) mod 2^18; then q_i >= (2*c(b)-1)*53^b. Retaining this one coefficient and the old B for every other suffix row gives

    53^m+1 >= (53*h-1)*(2*c(b)-1)*B^(r-1)*53^(b+V-1).

Define L(r,b) by 53^(L+1) <= (53*h-1)*(2*c(b)-1)*B^(r-1) < 53^(L+2). Since 53^m+1 < 53^(m+1), we get b+V+L(r,b) <= m. Also L(r,b) >= L_old(r) defined with the numerator 52*B^r, because h>=1 and c(b)>=1029.

## Global coefficient cap and finite recurrence

For t positive rows, the marked zero row gives 2P B^t <= 53^D+1. For any one of these positive rows, keeping its sharper coefficient and the old B for the others yields

    2P*(2*c(b)-1)*B^(t-1) <= 53^D+1.

For a proposed D<=D0 this bounds each coefficient by K=floor((53^D0+1)/(2P B^(t-1))). It also bounds t by the original scalar inequality with D0.

With U=D+sum of earlier positive exponents, V=m-U. Every next exponent b must satisfy

    1 <= b <= min(floor(m/3), U-L_old(r)),
    b+L(r,b) <= U,
    2*c(b)-1 <= K.

If evenness is assumed, b must be even. Starting with Ubar=D0, choose the largest b satisfying these tests with Ubar in place of U and update Ubar to Ubar+b. If there is no such b the hypothetical factorization is impossible. Inductively this is an upper bound on the true running U: every feasible actual b remains feasible at a larger Ubar, so the actual next U is bounded by the greedy update. Dropping the sortedness constraints in this numerical recurrence only enlarges the set of feasible continuations. At the end actual U=m. The t=0 case has U=D<=D0 and is included.

The attached Python script computes all modular inverses and floor logs exactly, scans every t in the finite allowed interval, and rules out the eight deficit thresholds in stdout.txt. The parity improvement uses even m and hence even D. The separate prime-only progression premise is not used in the first row. No upper bound on the outside contribution O is supplied: this strengthens O>=e-m+D_min in the exact valuation balance.

Run `python -I verify_crt.py` from this directory. The arithmetic replay receipt contains the source and stdout SHA-256, exit status and interpreter version. Formalization remains open.
