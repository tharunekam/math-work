# Independent audit of the height-432 weighted tail

The claimed conditional reduction to heights through 431 holds under the previously audited separated-mask, pressure, fractional-transfer, dense-stage and sparse-cone inputs. The additional room is 0.015853848151655574 times B. This is a paper and exact-arithmetic verification.

## Integer windows and both moments

Let the interval start be x=qW+u with 0≤u≤W. Its unscaled weighted mass is G times `(1-p)a(q)+p a(q+1)`, with p equal to the normalized low-bit-weight prefix before u. This holds also for q=−1 by setting a(−1)=0. Earlier intervals contribute nothing. Power-of-two alignment lets the half-open D-bins be majorized by the larger of the two closed endpoint values. Endpoint inclusivity can give a strict upper bound, which is sufficient.

For exponent p equal to one or two, sum the left endpoint powers over q at a fixed D-position. Convexity bounds this sum by G^p times the sum of a(q)^p. The two shifted coefficient sequences have equal total because the negative-boundary zero is included. Equality holds for exponent one. Replacing the left endpoint by the right one in an increasing W-block increases the sum over the R consecutive D-bins by exactly G^p times the positive increment of a^p across that W-block. Because a tends to zero, its total increasing variation from zero equals its total decreasing variation.

Write v=t^p. The decreasing transitions come exactly from even q≥0. For odd q whose increment carries through j≥1 trailing ones, the exponent changes by 1−j. At a wrap into the next period it changes by 1−c, allowing equality for c=1. The even-q decrease sums to (1−v) times the product of the geometric sum over whole periods and the (c−1)-bit binomial sum, or (1+v)^(c−1). This gives J and J1. Finally, each true finite residual of cost ≤m has weighted mass at least t^m and all other terms are nonnegative. Thus the scaled endpoint bounds apply individually to the original alphabet, and summing their squares is valid.

## Parameters and room

With m=h−1 and R≥256, the first moment divided by W is at most 1111847/1853952, strictly below 3/5. For the second moment, before rounding the logarithmic upper exponent, the factors depending on dimensions are
`2^((r−1)l−s−12h+27) (1+t)^(2s) t^(−2m) [2(1+t²)/(1+t)²]^c`.
The remaining factor is at most 257/[256(1−t²)]. Applying the upper bound l≤as+b₀m+2, s≤64h/7 and c≤5h/36−39 yields the recorded exponent −321943527/100000000−587407h/6300000000. The prefactor and the exponent give a bound below 1/8, sufficient for the square-root contribution. The ceiling guard l≤s−h−2 gives j≥s−l+2q−2≥3q+1 for each protected prefix with q≤h−1. Bounds for endpoint moments only use the edge-aligned integer intervals of the established local-coordinate argument.

The less-than-5h pressure dimension count allows both branches to charge once for each visited (h,s). Summing by the 36 residue classes of h makes each class an affine function times (1/32)^k. This gives the exact pressure-window cost 7987815/503840768. At H=432 the dense-envelope exponents H/6 and H/8 are integers, so the implementation's integer divisions at that base produce the exact dense bound. The independent rational aggregate equals the frozen receipt, including dense contributions, all pressure overheads and a strict remaining margin after the 0.98 base reserve.

The independent script `audit_weighted_tail.py` enumerated 1,245 finite residual-alphabet moment cases directly from integer starts and every admissible residual. It also evaluated 166 one-period weighted window diagnostics directly, including the negative boundary and the wrap across a full period, then resummed the exact infinite tails. It reconstructed the aggregate room and reproduced the original verifier receipt byte-for-byte in a temporary directory. The finite startup through 431 and formalization of these moment estimates remain outstanding.
