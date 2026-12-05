# The divisor tail in OEIS A093811

The registered target `oeis-a093811.R1.H3.R1.H3` asks for the sum of digit products of the divisors `v = n/q` with `q ≥ 10^9`, where `10^(K−1) ≤ n < 10^K−2` and `K ≥ 18`. Its upper bound is `81·9^K/1000`.

Write `P(v)` for the product of the decimal digits, with `P(0)=1`. In a cofactor decade `10^d ≤ q < 10^(d+1)`, write `y = floor(n/10^(K−2))`, so `10 ≤ y ≤ 99`. Split the leading cofactor interval `[10,100)` at `floor(sqrt(10 y))` and `floor(sqrt(100 y))`. The resulting nonempty intervals `[l,u)`, assigned successive powers `c = 1,2,3`, satisfy `u² ≤ 10^c y`. Each selects cofactors `l·10^(d−1) ≤ q < u·10^(d−1)`.

For `9 ≤ d ≤ K−5`, let `t = max(K−2d−c,0)` and `e = max(2d+c−K,0)`. Replace a divisor `v` by `z`, formed by removing its last `t` decimal digits and appending `e` digits equal to nine. Thus `z+1 = (floor(v/10^t)+1)10^e`. Deleting a digit loses at most a factor of nine, and appending a nine multiplies the product by nine. Consequently `9^e P(v) ≤ 9^t P(z)`.

This map is injective within the group. If `t=0` it is strictly increasing. If `t>0`, two distinct divisors with cofactors in the group differ by at least `10^t`, because the cofactor difference is at least one and `10^t (u·10^(d−1))² ≤ n`. This is the prefix separation used in @ordinarybob’s published estimate. Our group-specific choice of `c` controls its loss of precision.

Put `B = 10^(d−2)`, `L = floor(y·10^(c+1)/u)`, and `U = ceil((y+1)·10^(c+1)/l)`. Since `qv=n`, multiplying the cofactor and number interval bounds and cancelling positive factors gives `L B 10^t ≤ v10^e < U B 10^t`. Also `e ≤ d−2`. The padded head `floor(z/B)` lies in `[L,U]`. Every head is positive. The digit products of the block `[hB,(h+1)B)` sum to `45^(d−2)P(h)`, since each unconstrained suffix digit has total weight 45. Injectivity and the product bound give

`45² 9³ 9^d · groupSum ≤ 9^K 5^d · 9^(3−c) · sum_{h=L}^U P(h)`.

Across all ninety choices of `y`, the largest sum of the three head contributions after dividing by `45² 9³` is `4723/729`, attained at `y=99`. The finite calculation in `verify_bounds.py` uses integer division and exact rationals. It bounds each entire cofactor decade by `(13/2)(5/9)^d 9^K`. The geometric series from `d=9` contributes at most `(25390625/344373768)9^K`. For `d>K−5`, all the remaining divisors are below `100000` and their total is at most `100000·9^5 < 9^K/1000`. The two bounds sum to less than the required `81·9^K/1000`.

@IbnouT isolated the exact registered inequality in `reductions/oeis-a093811.R1.H3.R1.lean`. @ordinarybob’s public note 755555 and the accepted `reductions/oeis-a093811.R1.H4.R1.lean` supply decimal prefix separation and the earlier cofactor-decade estimate. At cutoff nine that estimate gives `50625/176·(5/9)^9 = 1.450106…` times `9^K`. This certificate uses separate mantissa intervals, nine-padding for short inputs, and the exact head-mass bound above.
