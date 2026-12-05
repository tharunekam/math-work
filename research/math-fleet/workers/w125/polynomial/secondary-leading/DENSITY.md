# How many secondary coefficients can support infinitely many hits?

Fix a positive denominator `q` and one of the three leading index coefficients `α∈{4/3,10/3,20/3}`. Write the first two nonzero terms of the centered rational polynomial index as

    P(X)+1/2 = α X^d + (t/q) X^j + lower powers,   0≤j<d.

For `|t|≤B`, the number of distinct nonzero integer numerators `t` for which **some** such polynomial can yield infinitely many triangular outputs `D(T(P(10^k)))` is

    O_q((1+log B)² B^τ),   τ = ½ log₁₀(323/25) = 0.5556312568…

In particular this is O_q(B^0.556). A direct square-spacing argument first gives exponent σ=(1+log₁₀(2cos(π/11)))/2=0.6415358972…; applying a collision estimate at a valuation-dependent split gives the stronger count above. The bound permits arbitrary lower coefficients and arbitrary degrees; its implied constant may depend on the fixed denominator. It counts the numerators meeting a necessary condition. It does not produce a qualifying infinite family.

## A finite set of tails

Let `b` be 8, 5 or 2 for the three respective choices of `α`. Choose an integer `s=ceil(log₁₀ B)+O_q(1)` so that

    0 < z = b 10^s/9 + αt/q < 10^s

for every allowed `t`. The long leading repdigit of `T(P(10^k))` is then followed at the first correction scale by the padded `s` integer digits and fractional digits of `z`. To see the normalization, put `e=d+j`. The leading quadratic term is exactly `b10^L/9`, where `L=2dk,2dk+1,2dk+2` respectively. Subtract the integer `b(10^L−1)/9`; the difference divided by `10^(ek)` tends to `αt/q`. At a cut `ek+s` positions from the bottom, the normalized low block therefore tends to `z` while the digit above it is `b`. The strict inequalities prevent a carry into the upper word for sufficiently large `k`.

Take the associated limiting expansion of `z`. At any terminating decimal (also a noninteger terminating decimal), allow the appropriate zero-tail or nine-tail expansion. At an integer, the nine-tail choice reduces the integer part by one. The residual has eventually fixed sign because it is a rational polynomial in inverse powers of `10^k`; allowing both expansions also suffices for an upper bound.

The first `s` absolute differences, starting from `b` and following the padded integer prefix, form a padded output `I` between 0 and `10^s−1`. The later differences have total normalized value `F∈[0,1]`, including the edge from the last integer digit to the first fractional digit. Hence

    lim D(T(P(10^k)))/10^(ek) = I+F.

The fractional part of `z` has denominator dividing `lcm(9,3q)`. Its limiting expansions give only finitely many eventually periodic tails, and their difference words are eventually periodic. Together with the ten possible last integer digits, this gives a finite `q`-dependent set of rational values `F`, with a common denominator `D`.

If infinitely many hits exist and `I+F>0`, the [polynomial square-value criterion](../RIGIDITY.md) makes `8(I+F)` a rational square: it is the leading coefficient of a polynomial square on one eventual progression. When `I+F=0`, the same necessary square condition holds automatically. Fix the terminal digit and the particular fractional tail choice for the rest of the count. A compatible integer prefix and this specified tail recover `z`, and therefore recover at most one `t`.

## Square spacing and inverse digit paths

For fixed `F`, every eligible output satisfies

    k² = 8D² I + 8D² F

for some nonnegative integer `k`. Indeed `D√(8(I+F))` is a rational number whose square is an integer, hence an integer. For positive `I` with `n` significant digits, the gap between two eligible values of `I` is at least `c_q 10^(n/2)` for some constant `c_q>0`, by the difference of squares. A high prefix of `l=ceil(n/2)` significant digits leaves an interval of length `10^h`, `h=floor(n/2)`, so admits at most `O_q(1)` square-compatible suffix words.

A fixed absolute-difference digit `a` has transition matrix `A_a(i,j)=1` precisely when `|i−j|=a` for decimal digits `i,j`. The matrix `A_0` is the identity. For `a>0`, the graph is a union of paths on at most ten vertices, so the symmetric matrix has Euclidean operator norm at most `ρ=2cos(π/11)`. A given length-`h` output suffix has at most `√10 ρ^h` integer-digit realizations from any fixed digit, by applying the product of its transition matrices to the all-ones vector.

The `s−n` initial zero output digits force a constant input prefix from `b`. Sum over *input* prefixes of the next `l` digits. There are exactly `10^l` possibilities before any constraints, and each gives one output prefix. For each input prefix there are only `O_q(1)` eligible output suffixes and each has at most `√10ρ^h` continuations. The bound for this length is `O_q(10^lρ^h)`. Summing geometrically over `1≤n≤s`, and adding the single constant path for `I=0`, proves the elementary exponent σ. The finitely many tails and terminal digits change only the implied constant.

For comparison, estimating a moment of the entire output word cannot improve that exponent on its own. The exponential rate `λ_p` for the `p`th sum of inverse multiplicities is at least `max(10,ρ^p)`: diagonal tuples of input paths give `10^s`, and the output consisting entirely of ones has multiplicity of order `ρ^s` from each starting digit by the path graph. Thus the whole-word Hölder exponent `(1−1/p)/2+(log₁₀ λ_p)/p` is at least the elementary bound σ.

## An improved exponent from both ends of the square

The stronger count is

    O_q((1+log B)² B^τ),   τ = ½ log₁₀(323/25) = 0.5556312568…

In particular the count is `O_q(B^0.556)`. The two ends of each square-compatible output determine its integer root up to bounded multiplicity after specifying that root's 2- and 5-adic valuations. The location of the split depends on those valuations.

### Inverse paths with the same output

Write `m_i(w)` for the number of integer-digit paths starting at digit `i` with output word `w` of length `r`. A pair of paths contributes to `Σ_{|w|=r}m_i(w)²` exactly when their successive absolute-difference digits agree. Their digit pair `(a,b)` starts at `(i,i)`, and its two entries keep equal parity because a common difference gives the same parity change to both. Interchanging the entries preserves future counts. Use the 30 unordered digit pairs of equal parity as states. From a representative `(a,b)`, enumerate all **ordered** new digits `(u,v)` satisfying `|u−a|=|v−b|`, and add one to the coordinate of their sorted state. Call this integer matrix `T`. The orientation of the source does not affect these multiplicities. Then the desired sum is the `(i,i)` coordinate of `T^r 1`.

The [exact integer verifier](verify-moment.py) takes `w=T^18 1`. It checks every coordinate of `25Tw≤323w`, with all coordinates of `w` strictly positive. The least integer margin in `323w−25Tw` is **695226642688180064**. Positivity and induction therefore give

    Σ_{|u|=r}m_i(u)² ≤ C λ^r,    λ=323/25,

with an absolute constant for all ten starting digits. Summing over starting digits also bounds `Σ_u (max_i m_i(u))²` by `10Cλ^r`.

### A split adapted to the integer root

Fix one fractional tail as before. Write `k²=C₀+M I` with `M=8D²>0` and `C₀=8D²F≥0` fixed. For an eligible positive `I` of `n` significant digits, `k≈_q10^(n/2)`; more explicitly it is bounded above and below by positive fixed multiples of that quantity. Group the roots by their **exact** valuations `u=v₂(k)` and `v=v₅(k)`. Set `G=2^u5^v` and use

    h=min(n, ceil(n/2+log₁₀G))

low digits, leaving `n−h` high digits. In each stratum, `10^h` is comparable within fixed `q`-dependent factors to `G 10^(n/2)`. This is immediate before clipping; when clipping at `n` occurs, use `G≤k≪_q10^(n/2)`.

1. **High prefix.** Fixing the high `n−h` output digits puts `I` in an interval of length `10^h`. Distinct eligible roots in this stratum differ by at least `G` because they are multiples of `G`. Their squares differ by at least a fixed multiple of `G10^(n/2)`; dividing by the fixed `M` shows that the interval contains only `O_q(1)` such roots.
2. **Low suffix.** Fixing the low `h` output digits fixes `k² mod 10^h`. At `p=2,5` let `a=v_p(k)`. If `2a<h`, division by `p^(2a)` fixes the square of a unit modulo `p^(h−2a)`. There are at most four unit roots at 2 and at most two at 5, so `k` lies in that many residue classes modulo `p^(h−a)`. If `2a≥h`, divisibility by `p^a` puts `k` in the zero class modulo `p^max(0,h−a)`. The Chinese remainder theorem gives at most eight residue classes modulo a number at least `10^h/G`. That step is at least a fixed positive multiple of `10^(n/2)`, whereas the entire interval of `k` has length `O_q(10^(n/2))`. Thus this suffix also admits only `O_q(1)` roots in the stratum.

For each root let `U_k,V_k` be its padded high and low digit words of lengths `n−h,h`. The leading zero output digits before the significant word force the input to remain at `b`. The number of full paths from this starting point is at most `m_b(U_k) max_i m_i(V_k)`. Each half-word has bounded fibers by the preceding two checks. Consequently

    Σ_k m_b(U_k)² ≪_q λ^(n−h),
    Σ_k (max_i m_i(V_k))² ≪_q λ^h.

Cauchy–Schwarz bounds the path count for the entire stratum by `O_q(λ^(n/2))`. There are `O_q((1+n)²)` valuation pairs, since `2^u5^v≤k≪_q10^(n/2)`. Summing across strata and then geometrically over `n≤s` gives the claimed bound. The case `I=0` still has just the constant length-`s` input path for each chosen tail. All exponents and constants above count only candidates for an infinite index family.
