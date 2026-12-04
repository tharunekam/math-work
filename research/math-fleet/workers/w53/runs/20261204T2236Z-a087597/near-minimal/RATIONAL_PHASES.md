# Finiteness at the square-root scale in three decimal phases

Write L for the digit length of an ordinary positive triangular number m, a for its leading digit, and D(m) for the adjacent decimal digit differences read as one integer. Suppose either L is even and a is 2 or 8, or L is odd and a is 5. For each real C>0 only finitely many such m have both D(m) triangular and D(m)≤C√m. Thus along any unbounded sequence of A087597 terms in these three phases, D(m)/√m tends to infinity.

## Reduction to finitely many fixed integers

Write m=T(n), L=2s+r with r in {0,1}, X=10^s and y=3(2n+1). For decimal digits dᵢ indexed from the units, telescoping gives

    9m = a·10ᴸ − d₀ + 10 Σ (dᵢ−dᵢ₊₁)10ⁱ,
    |y²−8a·10ᴸ| ≤ 80D(m)+81.

In the specified phases α=√(8a·10ʳ) equals 4, 8 or 20. Since m<10ʳX², the inequality and the sum of the two positive roots bound |y−αX| by a constant depending only on C. The odd integer b=y−αX belongs to a fixed finite set. On each resulting subsequence

    9m = A X²+B X+E,
    A=a·10ʳ,   B=αb/4,   E=(b²−9)/8.

All coefficients are integers. The number of possible b depends on C.

## Decimal stabilization for a fixed b

At the base-X units place choose c₀ in {0,…,9}, congruent to −E modulo 9, so that 0≤(c₀X+E)/9<X for all sufficiently large X=10^s. A nonzero residue specifies 1 through 8. For residue zero choose 0 when E≥0 and 9 when E<0. At the next place do the same with B−c₀ in place of E to obtain c₁. The base-X expansion of m now has constant top (A−c₁)/9, middle digit (c₁X+B−c₀)/9 and bottom digit (c₀X+E)/9. The top is a nonnegative integer whenever these m are integers and positive for unbounded X, allowing a zero top digit.

A padded base-X digit (cX+e)/9 equals c(10^s−1)/9+(c+e)/9. Its decimal word consists of one digit c repeated s−h times and a fixed h-digit suffix. Indeed choose h large enough that the fixed integer c(10^h−1)/9+(c+e)/9 lies in [0,10^h). This works also for c=0,9 by the preceding sign choices. After omitting true leading zeros, the decimal word of m is therefore a concatenation of constant words and at most two growing single-digit runs. All digit differences internal to those runs vanish. The surviving digit differences have fixed values and positions js+v with j∈{0,1,2} and v fixed. Consequently D(m)=P(X) for one rational polynomial of degree at most two for all sufficiently large s in this fixed phase. If the original quadratic coefficients fail the integer condition there are no such m.

On an infinite subsequence with D(m)≤C√m the quadratic coefficient of P vanishes. Its linear coefficient is nonzero. Indeed y²−α²X²=2αbX+b² is unbounded since b is odd. The telescoping inequality then forces D(m) to grow. We have 8D(m)+1=pX+q, where p>0 and q≠0. If q were zero, 8D(m)+1=p10^s would have positive 2-adic valuation for all sufficiently large s, whereas 8D(m)+1 is odd.

## Integral points

If D(m) is triangular, its discriminant 8D(m)+1 is an odd square z². Fix s modulo 3, write s=3j+e, and take an integer H≥1 clearing the denominators of p and q. Then

    (Hz)² = H²p·10ᵉ (10ʲ)³ + H²q.

The cubic has distinct roots because both coefficients are nonzero. Siegel's integral-point theorem gives finitely many integral pairs on this elliptic curve. There are finitely many choices of b and e. This proves the claim. The argument supplies a finiteness result without an effective last exception.

The prior affine work studied input indices of fixed rational slope in 10^s, including endpoint tests and many exclusions. This argument turns an inequality on D for arbitrary triangular inputs in the rational leading phases into finitely many such slopes and treats the vanishing quadratic coefficient directly. The fifteen remaining leading phases with irrational √(8a·10ʳ), and families where D/√m is unbounded, remain open here.

References: D. Ridout, *Rational approximations to algebraic numbers* (1957), DOI 10.1112/S0025579300001182, for the separate all-phase exponent bound. The rational-phase argument above only uses the integral-point theorem. A statement of Siegel's theorem for curves is given in A. Turchet, *Arithmetic of surfaces and hyperbolicity*, §1.1, https://ricerca.mat.uniroma3.it/users/aturchet/files/PhD_Thesis-Turchet.pdf. Prior project frontier: https://github.com/tharunekam/math-work/blob/3b8abd80546beb7ad54eab21bf4d2f08e04cfce5/research/lefttosolve/oeis-a087597/continuations/math04-20261204/AFFINE_FRONTIER.md.
