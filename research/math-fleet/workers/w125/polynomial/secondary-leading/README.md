# Second coefficients of polynomial index families near a repdigit

Write T(n)=n(n+1)/2 and let D take adjacent unsigned decimal differences. Let P be a rational polynomial for which P(10^k) is a positive integer along an infinite set of exponents. Suppose

    P(X)+1/2 = αX^d + βX^j + lower powers,    d>j≥0,    β≠0,

with α equal to 4/3, 10/3, or 20/3. These are the three normalized nonterminating leading coefficients for which the limiting transform at scale X^(2d) vanishes. Set e=d+j and set b=8,5,2 respectively. If infinitely many D(T(P(10^k))) are triangular, one of the following explicitly calculable positive rationals K has 8K a rational square. This condition depends only on α and β. Any degrees and any remaining rational coefficients are allowed.

## The next leading coefficient

Put X=10^k. The triangular number m=T(P(X)) has L=2dk, 2dk+1 or 2dk+2 digits respectively, for large k. The corresponding repdigit R=b(10^L−1)/9 satisfies

    m−R = αβX^e + o(X^e).

Choose s≥1 so large that z=b·10^s/9+αβ lies strictly between 0 and 10^s. Split off the low ek+s digits of m. The digits above this cut agree with R for large k: the low block before reduction, divided by X^e, tends to the interior point z. The preceding digit is b. Read the s integer positions of z with leading zeros, as necessary, followed by its infinite decimal tail. A terminating z allows its zero and nine representations. The actual normalized low block eventually approaches from a fixed side (or equals z), because the error after division by X^e is a rational polynomial in 1/X with eventual fixed sign. For equality take the zero convention.

Take adjacent absolute differences starting from b. Put each difference at the place of the less significant digit, starting at place 10^(s−1) and continuing after the decimal point. Their sum K is the limit of D(m)/X^e. Indeed each fixed prefix agrees eventually and the contribution past the r-th fractional place is at most 10^(−r). The digits of a rational number are eventually periodic, so K is rational. The positive lower bound for this limit also follows directly from |9m−b10^L|≤9+10D(m) and αβ≠0. By the [polynomial rigidity theorem](../RIGIDITY.md), on an infinite qualifying progression the stabilized polynomial 8D+1 must be a polynomial square over Q. Its leading coefficient is 8K. See the [fixed-denominator count](DENSITY.md) for an asymptotic bound uniform over all choices of lower terms and degrees.

## A terminal-digit obstruction valid at every scale

Suppose C=9αβ=10^t C₀ for an integer t and nonzero integer C₀ with 10 not dividing C₀. Moving the cut by t digit positions normalizes the perturbation to C₀: choose s sufficiently large with s+t≥1, cut at ek+s+t, then divide the new low block by 10^t X^e. Its endpoint is z₀=(b10^s+C₀)/9 and K is 10^t times the transform of z₀ from b. Write z₀=B+h/9 with 0≤h≤9 and integer B represented in s positions. The fractional tail is constant h. A terminating endpoint is an integer; include the alternative B=z₀−1,h=9 for approach from below. If I is the integer contribution of the transitions from b through B, and u is the units digit of B, set M=10I+|u−h|. Then

    8K = 2^(t+2)·5^(t−1)·M,      u−h ≡ −C₀ (mod 10).

The congruence follows from 9B+h=b10^s+C₀. If t is even, every C₀ prime to 5 is excluded by the odd 5-adic valuation. If t is odd, every odd C₀ is excluded by the odd 2-adic valuation. In addition, when t is odd and C₀ is prime to 5, the 5-adic unit of 8K is 2^(t+2)M modulo 5. Its first factor and the residue 2 are nonsquares; −1 is a square. A square therefore requires C₀≡±2 (mod 5). In particular, normalized signed C₀ can only end in 5 when t is even, and only in 2 or 8 when t is odd. These are necessary conditions; the full rational square test is stricter.

## Exact search across 600,000 parameter pairs

Take α=a/3 with a=4,10,20 and β=v/3 with 1≤|v|≤100,000. Here t can be left at zero in the unnormalized endpoint formula, with integer C=av. Then 8K=4M/5, which is a rational square exactly when 5M is an integer square. Each endpoint convention was tested when applicable. The number of pairs passing at least one convention was

| a | Tested | Passed | Excluded |
|---:|---:|---:|---:|
| 4 | 200,000 | 234 | 199,766 |
| 10 | 200,000 | 401 | 199,599 |
| 20 | 200,000 | 615 | 199,385 |
| All | 600,000 | 1,250 | 598,750 |

Each excluded pair rules out infinitely many hits for **every** fixed polynomial having those top two terms in P+1/2. A pass only preserves a necessary leading-coefficient condition. Previous tests of specific cubics additionally used the lower coefficients.

Run `python screen.py 100000` to generate [the complete list](leading-candidates.json). Run `node verify.mjs leading-candidates.json` for the independent check. It reconstructs long integer decimal blocks at both sides of each endpoint, reads and checks the stable differences, independently tests the integer square and compares every parameter. The accepted triples (a,v,ordered [tail,10K] pairs) have SHA-256 `15e6b204ab08d1fd066f89b372ef90f161ebb71d7a09ce84b27ba7328dcd9e5b` under the verifier's serialization. Both programs ran to completion.
