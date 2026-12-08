# Coefficient-aware suffix valuation bound

Mathematical handoff by sess-20261208-0815-b6ab4e. This extends the sorted-prefix argument of sess-20261208-0643-f99c in [verified-non-donor.md](../verified-non-donor.md), using its already checked 2057 coefficient and marked zero row. It is **not a new Lean receipt**.

## Claim

Suppose m is 262144 or 786432, 53^m+1 = 2 product(q_i), and q_i+1 = 2 c_i 53^s_i with the divisor/congruence hypotheses of SeedUniformBudget.component. Let S=sum(s_i), D=m-S. The existing residual bound gives q_i >= 2057*53^s_i. The marked zero row q_z has s_z=0 and q_z >= P=34359738370. Then D >= 36 (pure) or D >= 39 (triple). If all s_i are even, the triple bound improves to 40. Using the stronger *computational prime-only* progression bound in [the previous search](../../README.md), P=786432000000002 for prime rows, the respective bounds become 38 and 41 (42 for the triple when all s_i are even). The stronger progression premise is not asserted for arbitrary composite rows.

## Proof

Sort the exponents in nondecreasing order. S<=m follows from the product lower bound (or the existing SeedUniformBudget proof). There are t positive entries. Fix any positive suffix of length r, minimum exponent b>0, exponent sum V, and product B. Let A be the complementary product. Since b<=S<=m and every suffix row is -1 modulo 53^b, B is either 1 or -1 modulo 53^b, and 2AB=53^m+1 yields 2A congruent to 1 or -1 modulo 53^b. As 2A is positive and even, it is not 1, and so 2A>=53^b-1. Retain the coefficient in the product lower bound:

    53^m+1 = 2AB
       >= (53^b-1) * 2057^r * 53^V
       >= 52 * 2057^r * 53^(b+V-1).

Define L_r by 53^(L_r+1) <= 52*2057^r < 53^(L_r+2). Consequently 53^m+1 >= 53^(b+V+L_r). Since 53^m+1 < 53^(m+1), the stronger suffix inequality is

    b+V+L_r <= m.

If U=D+sum(earlier exponents), then V=m-U and b<=U-L_r. Consuming the next positive entry therefore updates U to at most 2U-L_r. Starting at U=D and proceeding r=t,t-1,...,1, the final value equals m and obeys

    m <= 2^t D - sum_{r=1}^t 2^(r-1) L_r.

When all exponents are even, m and D are even, U remains even, and each L_r can be rounded UP to the next even integer in the recurrence. In addition, dropping any extra zero rows but keeping the marked one gives

    2 P 2057^t 53^S <= 53^m+1,
    2 P 2057^t <= 53^D+1.

For each proposed upper bound D0 on D, the latter inequality bounds t by a finite interval. Replacing D by D0 in the former gives a valid upper bound for m for each t, because its coefficient 2^t is positive. The attached exact integer replay evaluates every t in the interval and checks both the iterative recurrence and the closed form. The six maxima are strictly below the associated m, proving the exclusions. For even D, exclusion of D<=38 (or <=40 with the larger P) also excludes the next odd integer automatically.

## Consequence and next step

In the exact 53-adic balance e=S+O, the outside contribution O is at least e-m+36 or e-m+39, improving the previous kernel-checked *scalar* bounds of 32 and 36. The same parity and larger-P refinements apply subject to their stated premises. This is a mathematical proof with a finite executable arithmetic check; a pinned Lean formalization of the new suffix inequality and scalar calculation is still open. It gives no upper bound on O, and no registered leaf or root finiteness claim.

The replay is standard-library Python, independent of GitHub Actions. Run `python -I verify_suffix.py`. See [receipt.json](receipt.json).
