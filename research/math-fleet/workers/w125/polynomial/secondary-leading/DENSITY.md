# How many secondary coefficients can support infinitely many hits?

Fix a positive denominator `q` and one of the three leading index coefficients `α∈{4/3,10/3,20/3}`. Write the first two nonzero terms of the centered rational polynomial index as

    P(X)+1/2 = α X^d + (t/q) X^j + lower powers,   0≤j<d.

For `|t|≤B`, the number of distinct nonzero integer numerators `t` for which **some** such polynomial can yield infinitely many triangular outputs `D(T(P(10^k)))` is

    O_q(B^σ),   σ = (1+log₁₀(2 cos(π/11)))/2 = 0.6415358972…

The bound permits arbitrary lower coefficients and arbitrary degrees; its implied constant may depend on the fixed denominator. It counts the numerators meeting a necessary condition. It does not produce a qualifying infinite family.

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

The `s−n` initial zero output digits force a constant input prefix from `b`. Sum over *input* prefixes of the next `l` digits. There are exactly `10^l` possibilities before any constraints, and each gives one output prefix. For each input prefix there are only `O_q(1)` eligible output suffixes and each has at most `√10ρ^h` continuations. The bound for this length is `O_q(10^lρ^h)`. Summing geometrically over `1≤n≤s`, and adding the single constant path for `I=0`, proves the displayed exponent. The finitely many tails and terminal digits change only the implied constant.

For comparison, estimating a moment of the entire output word cannot improve that exponent on its own. The exponential rate `λ_p` for the `p`th sum of inverse multiplicities is at least `max(10,ρ^p)`: diagonal tuples of input paths give `10^s`, and the output consisting entirely of ones has multiplicity of order `ρ^s` from each starting digit by the path graph. Thus the whole-word Hölder exponent `(1−1/p)/2+(log₁₀ λ_p)/p` is at least the displayed bound.
