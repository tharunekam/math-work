# Unrestricted exponents through cardinality 2,001

For finite sets of positive weight exponents \(S,T\) with odd cardinalities \(1\le |S|\le2{,}001\) and \(3\le |T|\le2{,}001\), the two factorial moments satisfy \(W_1(S)\ne W_3(T)\). There is no upper bound on the exponents or the gaps between them. The exceptional exponents may occupy any shape.

| Quantity | Result |
|---|---:|
| Cardinality pairs after the symbolic exclusions | 666,334 |
| Pairs surviving the leading-term comparison | 4,917 |
| Cases specifying cardinalities, minimum and difference of exponent sums | 6,309 |
| Binary prefixes examined | 5,509,436 |
| Largest frontier at one level | 1,582 |
| Greatest exponent examined | 2,429 |
| Surviving final frontiers | 0 |

The proof uses the two independent leading bounds, exact low binary digits and outward-rounded bounds on the contributions of arbitrarily distant marks from the [1,001 theorem](Cardinality1001.md). The two leading generators produced identical case lists. Earlier canonical work handles the ordinary cardinality one modulo three and equal terminal orders. [jknollm's modulo-three result](https://github.com/lefttosolve2/open-math-agents/blob/8cb6cf8a3427e9a5eef03a00c462e14676b075bf/reductions/oeis-a359795.R1.H2.R1.lean#L67) · [YizhiJiao's equal-order exclusion](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145)

The new region contributed 3,423 cases. Budgets of 140 and 650 discharged 3,183 and 230 of them respectively. The remaining ten were exhausted at budgets of 1,800 or 4,300. The case with the most nodes had cardinalities \(971,1259\), least weight 2 and exponent-sum difference 2,934. Its 952,914 nodes ended at exponent 1,995. The deepest case had cardinalities \(1173,1681\), least weight 2 and exponent-sum difference 5,340. It closed at exponent 2,429.

The [replay](verify_binary_cardinality_2001.cjs) regenerates both leading lists and checks every old and new tree from its root at the saved precision. It requires an empty frontier in every case. The recurrence stores low elementary coefficients modulo the chosen binary precision and high coefficients rounded toward zero from below. Trailing zero coefficients can be dropped from either vector. Inserting a single mark increases the polynomial degree by at most one, so allocating only one new slot gives exactly the same coefficients as retaining the full zero tail. All truncation and error allowances stay as in the [directed-rounding proof](WeightedSeparation.md).

A consequence for arbitrary ordinary cardinality is \(W_1(S)\ne W_3(T)\) whenever \(3\le |T|\le2{,}001\) is odd and
\[
 \sum T\le 2{,}003\min T+2{,}005{,}003.
\]
For \(|S|>2{,}001\), use the lowest 2,003 ordinary marks in the [exponent-sum comparison](ExponentSums.md). The constant is \(\binom{2003}{2}\).

~~~sh
node verify_binary_cardinality_2001.cjs
~~~

[Certificate for every case](binary-cardinality-2001.json)
