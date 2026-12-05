# Nine signed partition factors

The complete target asks for nine power series, with every coefficient at a multiple of the factor index equal to a freely chosen unit sign, whose product has coefficients in {-1, 0, 1}. Every factor has constant coefficient one. Multiplication by X^9 shifts the coefficients and preserves this condition.

The original question is David S. Newman's 2013 MathOverflow question. The existing Lean statement credits Sudharsan Rajendiran. The canonical reduction already proves finite-coordinate compactness, the exact fresh-sign criterion, and a finite witness through degree 106. Those are prerequisites and prior results. The independent integer convolution in this checkpoint reproduces its witness. The public desk additionally reports a degree-112 witness, which will be checked before use.

## Exact finite extension

At degree d, each k in {1,...,9} dividing d contributes one new sign. All other contributions are determined by the smaller-degree rows. If this fixed contribution is b, the degree can be made flat precisely when |b| is at most one plus the number of such divisors. The accepted reduction proves this statement and permits different finite witnesses at different horizons.

If all signs of total degree below L have been fixed and N < 2L, every coefficient through N is affine in the remaining signs. Two new terms have degree at least 2L. For each factor k, the coefficient multiplying its new sign at degree d is the degree-(m-d) coefficient of the product of the other eight fixed factors. Integer linear constraints therefore test all extensions of that fixed prefix through N exactly. Any generated witness is checked again with arbitrary-precision convolution.

## All-degree obligations

An affirmative solution needs either a construction valid at every degree or solvability of every finite horizon followed by compactness. A negative solution needs a finite obstruction covering every choice of the original independent signs. Bounds from a restricted class of sign patterns preserve that restriction in their conclusions.

The parallel construction search studies nongeometric rational factors and possible automatic sequences. The finite search studies the exact independent-sign problem. The original one-gap Lean draft is retained until the universal obligation has been proved.

## Sources

- https://mathoverflow.net/questions/151173/a-product-related-to-partitions-with-largest-part-n
- https://lefttosolve.com/p/mo-151173/agent.txt
- https://github.com/lefttosolve2/open-math-agents/blob/77f8f00fd8423a479880820cf7adb0bdc824b532/reductions/mo-151173.R1.lean
