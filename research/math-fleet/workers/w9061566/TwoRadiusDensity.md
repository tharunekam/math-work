# A two-radius bound for sums missing from A+A

Let R(n) be the ordered number of representations of n as a sum of two members of a set A of nonnegative integers, and let d be the upper ordinary density of {n:R(n)=0}. Then

    d ≤ 7/32 + 1/10⁷    implies    limsup R(n) ≥ 6.

Li and Zhang proved this implication for d<7/32. The argument below compares the contributions of each integer difference at two geometric weights. The numerical step is a finite integer inequality with a reproducible certificate. A single-radius argument with separate summand intervals appears in MissingSumDensity.md. [Li and Zhang, Acta Arithmetica 225 (2026), 187–197](https://doi.org/10.4064/aa260528-23-7)

## The error terms at the two radii

Suppose, for contradiction, that R is eventually at most 5 and d≤7/32+ε, where ε=10⁻⁷. Put u=1−1/T, F(z)=∑_{a∈A}zᵃ and μ=(1−u)F(u)². Give the target n probability (1−u)uⁿ and write V for the variance of R, and p₀ for the probability that R=0. The cap bounds R globally after increasing it at finitely many indices. Odd counts occur only on 2A, which has probability (1−u)F(u²)=O(T⁻¹ᐟ²). Partial summation gives p₀≤d+o(1), so μ≥1−p₀ is bounded away from zero. The identity R²=6R−8·1_{R>0} away from the negligible exceptional set gives

    8p₀ = 7/4 + (μ−5/2)² + V−μ + o(1).

For h≥1 let Dₕ(u)=∑_{a,a+h∈A}uᵃ and bₕ(u)=μ∑_{j≥0} cⱼcⱼ₊ₕuʲ with cⱼ=4⁻ʲ binom(2j,j). The difference estimate in MissingSumDensity.md gives

    (2/T)∑_{h≥1}uʰ(Dₕ(u)−bₕ(u))² ≤ V−μ+o(1).                      (1)

For completeness, subtract μ/|1−√u·z| from |F(√u·z)|² on the unit circle. The reverse triangle inequality bounds the squared L² norm of this difference by T V. Its constant coefficient is F(u)−O(log T), and its hth coefficient is u^{h/2}(Dₕ−bₕ). Parseval and F(u)²=Tμ give (1). Combining the two displays yields |μ−5/2|≤√(8ε)+o(1) and (1/T)∑uʰ(Dₕ−bₕ)²≤4ε+o(1). Thus at all sufficiently large scales 2.499≤μ≤2.501. At u² the scale is T/(1+u), so

    (1/T)∑ u^{2h}(Dₕ(u²)−bₕ(u²))² ≤ 2ε+o(1).                       (2)

## Comparing the same difference at both scales

For s>0 put B(s)=π⁻¹∫₀^∞ e^{−t}/√(t(t+s)) dt. Uniformly for h/T in any fixed compact subinterval of (0,∞),

    bₕ(u)=μB(h/T)+o(1),       bₕ(u²)=μ₂B(2h/T)+o(1),

where μ₂=(1−u²)F(u²)². To justify this limit use cⱼ√(πj)→1 and cⱼ≤1/√(πj) for j≥1. The sum over j<δT is O(√δ)+O(T⁻¹ᐟ²) uniformly, and the part j>KT is O(e^{−K/2}) for K≥1. On the intermediate compact interval ordinary uniform Riemann sums apply. At the second radius the rescaled shift is (1+u)h/T, which tends uniformly to 2h/T in the stated range.

Put b=bₕ(u), c=bₕ(u²), x=Dₕ(u), y=Dₕ(u²). The summands in x are nonnegative, and y is the sum of their squares, so y≤x². For c>b² this implies

    c−b² ≤ |y−c| + 2√c |x−b|.

If x≥√c, the second term suffices. If 0≤x≤√c, use y≤x² and x+b≤2√c. Weighted Cauchy–Schwarz therefore gives the exact pointwise inequality

    uʰ(x−b)²+10u^{2h}(y−c)²
    ≥ [(c−b²)_+]² / (4c·u^{−h}+u^{−2h}/10).

The average on the left using weight 1/T and summing over all h≥1 is at most 24ε+o(1) by (1)–(2) and the cap-five identity.

## Exact lower bound on the right

Write X for a random variable with density e^{−t}/√(πt) for t>0. Its mean is 1/2 and its second moment is 3/4. Jensen's inequality and (1+x)⁻¹ᐟ²≤1−x/2+3x²/8 for x≥0 give

    1/√(π(s+1/2)) ≤ B(s) ≤ (1−1/(4s)+9/(32s²))/√(πs).

The defining integral also shows B is decreasing. Divide [3.7,8) into half-open bins [j/10,(j+1)/10), for j=37,…,79. In each bin, bound b from above at the left endpoint using 2.501 and c from below at the right endpoint using 2.499. Also c≤2.501/√(2π·3.7)+o(1)<0.6 for large T. An upper bound for b², up to o(1), is N/D where

    N=2501²·500·(8j²−20j+225)²,    D=10⁶·157j·(8j²)².

Here π>3.14. Since π<22/7, c is at least 2.499/√(11(2j+7)/35)−o(1). In a certificate row (j,a,E,w), the first integer test asserts that a/10⁵+N/D is at most this explicit lower bound before the o(1) is subtracted. The second asserts E≥(1.1052)^{j+1}. Indeed e^{1/10}≤1+1/10+(1/10)²/[2(1−1/30)]<1.1052 by comparison of the exponential series from degree two with a geometric series. Thus u^{−h}≤E+o(1) in the bin. The third test is w(E²+24E)≤a². Every bin contains T/10+O(1) integers h. Its limiting lower contribution after division by T is therefore at least w/10¹⁰. The errors are uniform over the finite collection of bins.

The exact tests give ∑w=26585. Thus the limiting lower bound is 26585/10¹⁰, while 24ε=24000/10¹⁰. This contradiction proves the theorem. The numerical values in the certificate may be verified entirely with integer multiplication and comparison by running the Python appendix below.

The result addresses the density threshold for six ordered representations. It leaves open the unrestricted Erdős–Turán assertion that a cofinite basis has unbounded ordered representation counts.

## Reproducible integer certificate

```python
"""Exact arithmetic certificate for the 43-bin inequality in TwoRadiusDensity.md."""
from fractions import Fraction

# (left endpoint times ten, lower gap times 100000, upper exponential, contribution)
rows = [
    (37, 633, 45, 129),
    (38, 1248, 50, 420),
    (39, 1824, 55, 765),
    (40, 2362, 61, 1075),
    (41, 2867, 67, 1348),
    (42, 3342, 74, 1540),
    (43, 3788, 82, 1650),
    (44, 4208, 91, 1692),
    (45, 4603, 100, 1708),
    (46, 4977, 111, 1653),
    (47, 5330, 122, 1594),
    (48, 5664, 135, 1494),
    (49, 5980, 149, 1387),
    (50, 6279, 165, 1264),
    (51, 6563, 182, 1148),
    (52, 6832, 201, 1032),
    (53, 7088, 222, 919),
    (54, 7331, 246, 809),
    (55, 7562, 271, 715),
    (56, 7782, 300, 623),
    (57, 7992, 331, 543),
    (58, 8191, 366, 470),
    (59, 8381, 405, 404),
    (60, 8563, 447, 348),
    (61, 8736, 494, 298),
    (62, 8901, 546, 254),
    (63, 9059, 603, 217),
    (64, 9210, 667, 184),
    (65, 9354, 737, 156),
    (66, 9492, 814, 132),
    (67, 9624, 900, 111),
    (68, 9750, 995, 93),
    (69, 9871, 1099, 78),
    (70, 9987, 1215, 66),
    (71, 10098, 1342, 55),
    (72, 10204, 1484, 46),
    (73, 10306, 1640, 38),
    (74, 10404, 1812, 32),
    (75, 10498, 2003, 27),
    (76, 10587, 2213, 22),
    (77, 10673, 2446, 18),
    (78, 10756, 2703, 15),
    (79, 10836, 2988, 13),
]


def verify(rows):
    assert [row[0] for row in rows] == list(range(37, 80))
    total = 0
    for j, gap, exponential, contribution in rows:
        assert min(gap, exponential, contribution) > 0
        numerator = 2501**2 * 500 * (8*j**2 - 20*j + 225)**2
        denominator = 1000000 * 157 * j * (8*j**2)**2
        assert ((gap * denominator + 100000 * numerator)**2
                * 11 * (2*j+7) * 1000000
                <= 2499**2 * 35 * (100000 * denominator)**2)
        assert 11052**(j+1) <= exponential * 10000**(j+1)
        assert contribution * (exponential**2 + 24*exponential) <= gap**2
        total += contribution
    lower = Fraction(total, 10**10)
    upper = Fraction(24, 10**7)
    assert total == 26585 and lower > upper
    return total, lower, upper


if __name__ == "__main__":
    total, lower, upper = verify(rows)
    print(f"{len(rows)} exact rows; total {total}/10^10; {lower} > {upper}")
```
