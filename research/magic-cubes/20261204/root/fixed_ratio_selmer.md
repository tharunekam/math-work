# Independent unconditional rank bounds for the numerical curves

The exact integer program `fixed_ratio_selmer.py` implements Section 3 of [Elkies–Rogers, *Elliptic Curves x³+y³=k of High Rank*](https://arxiv.org/pdf/math/0403116), printed page 5. For positive cube-free k it builds one column for each prime-power divisor, one row for each prime divisor congruent to 1 modulo 3, and the prescribed extra cubic-character row modulo 9 when k is 0, 1 or -1 modulo 9. The row for k divisible by 9 treats the 3-column as the negative sum of the other entries. The rank upper bound is the number of rows plus columns minus twice the matrix rank over F3, minus one.

This proof uses the algebraic 3-isogeny descent formula. It does not need a conjectural analytic rank, BSD, GRH, or certification of the cubic class group used by another rank algorithm. Trial division certifies every prime factor appearing in these small cases. The attached transcript contains every matrix and its rank, not just a decimal numerical approximation.

## Results

All eighteen previously recorded positive-coefficient progression ratios have unconditional rank upper bound one:

2, 3, 3/2, 5/2, 5/4, 6/5, 7, 7/2, 8/3, 8/5, 9/2, 9/7, 11/3, 11/6, 11/7, 11/8, 11/10, 12/11.

For t=a/b in lowest positive terms the program extracts k,c with a³+b³=k c³. The point (a/c,b/c) on X³+Y³=k is finite and nontrivial. Every resulting cube-free k exceeds two; the rational torsion on these Fermat cubics is trivial, as recalled in the same source. Thus these upper bounds are attained. This confirms the rank hypotheses used in the earlier independently audited height, generator and progression arguments. It does not replace those separate generator-saturation and exact-index checks.

The three concrete positive six-root controls with parameters 1519, 316 and 300030001 also have upper bound one. Their documented nontrivial points attain it. For the weighted gap-3367 construction, k=4222483867 has six prime factors and is 1 modulo 9. Its 7-by-6 matrix has rank three, yielding upper bound six. The independent six-point certificate in `algebra2/rank_six_verify.py` attains this bound, and that audit separately certifies saturation and all descent cosets.

These are rigorous ordinary arithmetic certificates for the stated elliptic curves. No Lean root checker was run on them, and none proves the full nine-cube existence or nonexistence statement.
