# A lower bound for the largest prime in the middle order

Let k≥3 be odd and let p<q<r be primes such that n=p⁴q⁹r² solves
kσ(n)=(k+1)n+k−1. Write x=q/p and R=r/q². Then

    R > 8/5.

For any sequence of such solutions with p→∞, there is also a bound

    liminf R ≥ α²√(1+α),

where α>1 is the unique real number greater than 1 satisfying
α¹²=1+α. The lower bound is approximately 1.62013. No assertion
of attainment is needed for either conclusion.

## Two complementary inequalities

Use N=k+1, F=1+p+⋯+p⁴ and ℓ=pq−N(p+q−1). The
[middle-order reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/middle-four-two-remainder.md)
gives ℓ>0, p≥5, k<pq/(p+q) and G<kqF/r²+2/q for the positive
integer G defined there. The [elimination identities](middle-order-delta.md)
give positive integers d,g such that

    g q⁹ < Np⁴r²,           d p⁴ = kqr+(p−1)G.

As p and q are distinct odd primes, q≥p+2. Hence
N<pq/(p+q−1)<q/2. The inequality for g now gives both

    R² > 2x⁴,                R² > x⁴(1+x−1/p).                (1)

For the second bound use q/N>(p+q−1)/p. Set E=(p−1)G/p⁴.
Since (p−1)F=p⁵−1 and p−1<q, one has

    0<E<kqp/r²+2/p⁴ < p⁵/(4q⁶)+2/p⁴ < 1/(3p).               (2)

The middle inequality follows from k<q/2 and r²>2q⁸/p⁴ by (1).
For the last inequality use p<q and p³≥125>24. The second exact
identity for d and the bound k<pq/(p+q) now imply

    R = (d−E)p⁴/(kq³) > (1−1/(3p))(1+x)/x⁴.                 (3)

## Uniform estimate

If x≥50/47, the first part of (1) gives R>8/5, since

    2(50/47)⁴−(8/5)² = 200416/121992025 > 0.

Suppose x<50/47. The [integer gap argument](near-diagonal-exclusion.md)
rules out q−p=2, so q−p≥4. It follows that 4/p≤x−1<3/47, whence
p≥63. Since (1+x)/x⁴=x⁻⁴+x⁻³ is decreasing, (3) gives

    R > (188/189)(97/47)(47/50)⁴ = 473329057/295312500 > 8/5.

This proves the uniform bound in both cases.

## Asymptotic estimate

If liminf R is finite, take a subsequence on which R tends to it.
The first part of (1) bounds x, so a further subsequence has x→c≥1.
Taking limits in (1) and (3) as p→∞ gives

    liminf R ≥ max{c²√(1+c), (1+c)/c⁴}.

The first function increases and the second decreases on [1,∞).
At 1 their respective values are √2 and 2. At large c the order
reverses. Their unique crossing α satisfies α¹²=1+α. Thus the
displayed maximum is at least α²√(1+α), as asserted. An infinite
liminf satisfies the same inequality immediately.

These estimates still permit r/q² above the given thresholds, and
they apply only to the specified prime order and exponent pattern.
