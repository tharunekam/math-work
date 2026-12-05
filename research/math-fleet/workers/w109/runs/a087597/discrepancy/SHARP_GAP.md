# Sharp left endpoint of the gap below 1/10

Among all positive integers m for which D(m)/m is strictly below one tenth, the supremum is

    r = 137269/1373010 = 0.09997669354192613…

The same supremum holds when m is restricted to positive triangular inputs. Every finite m lies strictly below this supremum if D(m)/m<1/10. The claim concerns the input's triangularity; triangularity of its output would impose a further restriction.

## Upper bound by a ten-state integer certificate

Put P=137269, Q=1373010. For a last decimal digit b define

    W(b) = max(11Q(b+1)−10P, 11Q(10−b)−100P),
    H(m) = 110(Q D(m)−P m)+W(m mod 10).

The ten weights are positive. Direct integer comparison for every b,a∈{0,…,9} gives

    110(Q|b−a|−Pa)+W(a) ≤ 10W(b).

Thus H(10m+a)≤10H(m): the digit append adds |b−a| to ten times the transform. Any word with H≤0, and all its extensions, has D(m)/m<P/Q because W>0. The provided script verifies these 100 inequalities using integers.

As in RESULT.md, define E(m)=D(m)−⌊m/10⌋. Nonzero prefix discrepancies preserve their signs. If E is negative after an append for the first time, the preceding prefix c satisfies E(c)=0 and cannot end in zero: appending a digit a to a zero ending gives nonnegative correction a. Hence c belongs to the sixteen nonzero doubling chains listed in RESULT.md. Enumerate c and the ten possible next digits, retaining exactly the first negative entries. The certificate verifies H(10c+a)≤0 for every such entry, with equality only at 12481. The only other positive m below one tenth satisfy E(m)=0 and have a nonzero final digit; these are themselves the sixteen doubling chains, all satisfying QD(m)<Pm. This proves the strict upper bound.

## Attaining the supremum as a limit

Start with decimal prefix 12481 and append arbitrarily long prefixes of the recurring word 9090…. The first input change from 1 to 9 contributes output digit 8, and every subsequent change contributes 9. Normalizing by the number of appended digits, the input tends to 12481+10/11 and its transform to 1247+9/10. The ratio is exactly r in the limit. The original prefix has negative discrepancy, so every extension is on the stipulated side of 1/10.

For each increasingly long prefix w of this word, let t be its length and let Z be its positive integer value. The interval [Z·10^(t+1),(Z+1)·10^(t+1)) consists of numbers with the chosen prefix. It contains a triangular number: the least n with Tₙ≥Z·10^(t+1) satisfies n≤2·10^(t+1), and more sharply n≤5·10ᵗ because Z<10ᵗ and T_(5·10ᵗ)≥10^(2t+1). Thus Tₙ−Z·10^(t+1)<n≤5·10ᵗ<10^(t+1). For arbitrary suffix digits the normalized input differs from Z by less than 1, and the normalized output differs from D(Z) by less than 1. Since Z grows without bound and D(Z)/Z tends to r, these triangular inputs have the same limiting ratio. Their lengths increase, giving infinitely many distinct triangular inputs. No such triangular-input sequence establishes that its transformed outputs are triangular.

The earlier elementary 10⁻⁶ gap uses no weight certificate; it follows also from this sharp gap.
