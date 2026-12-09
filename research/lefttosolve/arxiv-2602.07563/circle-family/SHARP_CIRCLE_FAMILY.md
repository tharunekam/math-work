# Sharp matching-numerator disks certified one rank at a time

Write $u=kz/(mn)$ and $d=k(k-1)/2$. For each rank with **both** an
algebraic coefficient certificate and its witness receipt below, the
standard recurrence numerator has no zero on the closed disk $|u|\le r_k$
for any real $m,n\ge k$, except for one simple real zero $u=r_k$ on the
square $m=n=k$. The radius is sharp, and the square's denominator does
not cancel this zero: it lies strictly between its first two poles.
No extrapolation to ranks without certificates is justified.

| Rank | Sharp normalized radius (approximate) | Strict angular coefficients | Positive endpoint coefficients | Exact recurrence checks |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 1.0195353267109581 | 38,829 | 483 | [10,648](RANK7_WITNESS.json) |
| 8 | 1.0144704231886266 | 90,972 | 840 | [24,389](RANK8_WITNESS.json) |
| 9 | 1.0111524424697760 | 191,844 | 1,368 | [50,653](RANK9_WITNESS.json) |
| 10 | 1.0088597691256491 | 372,645 | 2,115 | [97,336](RANK10_WITNESS.json) |

The coefficient receipts are [rank 7](RANK7_SHARP_COEFFICIENTS.json),
[rank 8](RANK8_SHARP_COEFFICIENTS.json), [rank 9](RANK9_SHARP_COEFFICIENTS_GMP.json)
and [rank 10](RANK10_SHARP_COEFFICIENTS_GMP.json). Each records a polynomial
and two exact rational isolating endpoints; the rounded radii in the table
are for orientation only. Rank seven was also reproduced with the [GMP backend](RANK7_SHARP_COEFFICIENTS_GMP.json).

A [separate verifier](independent_anchor_schur.py) recomputes the square
and nonsquare anchor polynomials directly over the rationals using
normalized pivots, without evaluating the bivariate family. It computes
all four counts at the lower and upper isolating endpoints for each rank
by integer Schur reduction, independently of the Routh test. Its
[16 exact counts](ANCHOR_SCHUR_7_10.json) agree: both anchor boards have
no zeros at or inside the lower radius; at the upper radius the square
has exactly one interior zero, the nonsquare has none, and neither has a
boundary zero. Run it with `python independent_anchor_schur.py`.

The mathematical proof is the same as the rank-six circle argument.
Here is a self-contained description to fix the precise meaning of each receipt.

1. Clear the original triangular recurrence, including exact cancellation of the auxiliary diagonal factors. Form the degree-at-most-$d$ polynomial in each of $M=m-k$, $N=n-k$ and $u$ given by $V=k^dP(m,n,mnu/k)/(mn)^k$. The program checks every term's degree and the normalization at zero. Independent direct recurrence evaluations at $(d+1)^3$ determining nodes identify this complete polynomial.
2. The primitive square polynomial $p=V(0,0,\cdot)/\operatorname{content}$ has a simple root $r_k$ in the exact rational interval recorded: there are opposite endpoint signs, and a Taylor bound makes its derivative negative throughout the interval. The interval is contained in $(1,1+1/[k(k-2)])$.
3. Set $A(s)=(1+s)^d V(M,N,r_k(s-1)/(s+1))=\sum a_j s^j$. For real $t$, $|A(it)|^2=\sum C_j(M,N)t^{2j}$ with $C_j=\sum_s(-1)^{j+s}a_sa_{2j-s}$. All $d(2d+1)^2$ coefficients in $C_0,\ldots,C_{d-1}$ are strictly positive. The remaining $C_d=V(M,N,r_k)^2$ is nonnegative. Every nonconstant monomial coefficient of $V(M,N,r_k)$ is strictly positive, while its constant coefficient vanishes. Thus no board has a zero on the radius circle except the square at the real point $r_k$.
4. An independent exact Routh computation at a rational radius slightly larger than $r_k$ gives zero interior roots at $(m,n)=(k+1,k+1)$ and one at $(k,k)$, with no boundary roots in either case. Along a path in the punctured nonnegative $(M,N)$ quadrant, no boundary crossing can occur at radius $r_k$. The argument principle gives zero interior zeros on every nonsquare board. The square count is exhausted by its simple real root.

For step 3, let $T=2^d\sum |[M^aN^bu^j]V|2^j$. On $0\le r\le2$ the sum of all absolute Cayley coefficients is at most $T$ and the derivative sum is at most $dT$. At a rational lower isolating endpoint $l$ the program rounds every coefficient down to the grid $1/B$, with at most $E=(d+1)^3$ such entries. If $h$ is the upper endpoint, each angular coefficient has outward uncertainty at most $2dT^2(h-l)+2TE/B+(E/B)^2$; each endpoint coefficient has uncertainty at most $dT(h-l)+1/B$. All reported minima are strictly above the applicable bound. Packed integer evaluation uses separate degree bound $2d$ per variable, and strictly separated signed digits. The plain Python version recovers balanced digits after each shift; the optional GMP code directly convolves symmetric index pairs and uses an independent centered-digit extraction, with exact agreement on the overlapping rank-seven check.

    g++ -std=c++17 -O2 rank_circle_products.cpp -lgmpxx -lgmp -o fast-products
    python rank_circle_certificate.py 7
    python rank_circle_certificate.py 7 ./fast-products
    python rank_circle_witness.py 7

Use the desired rank instead of 7. The witness records signs, bit lengths,
and binary SHA-256 digests of each exact Routh fraction. These calculations
are exact algebraic proofs of the stated finite-rank cases; they are
separate from any official Lean verdict on the unrestricted problem.
