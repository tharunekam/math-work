# A finite sixth-mark theorem for Campbell's interpolation family

Fix any five distinct positive integers x1,...,x5. Consider all positive integers T different from them, and every rational double-contact parameter rho in Campbell's construction applied to those six marks. There are only finitely many possibilities for T and the three distinct positive integer slopes of a model produced in these original input coordinates. The following bound is explicit. With A=sum(xi)+5, any solution satisfies

    T < max(256 A, ceil((4096 A⁴)^(1/3))).

In fact above this bound the generated polynomial cannot even have three distinct *real* roots in [-1,0]. This conclusion allows rho to vary with T. It concerns this interpolation family and imposes no restriction on unrelated elliptic constructions.

## Proof

Let G(X)=(X-T) product(X-xi) and write sqrt(G)=S(X)+e/X+O(1/X²) at positive infinity, S monic cubic. Put Q=(X-rho)S+e and F=Q²-(X-rho)²G. If e=0 the remainder has degree at most one and the polynomial is singular. Assume e≠0. Since F(rho)=e², any root s of F in [-1,0] forces

    rho = f_+(s) or f_-(s),   f_±(s) = s + e/(S(s) ± sqrt(G(s))).

We prove both functions strictly decreasing on the entire interval once T exceeds the stated threshold. Fix s in [-1,0] and set T'=T-s, yi=xi-s, A'=sum(yi)≤A. The translated Laurent expansion has polynomial S(X+s) and its X^-1 coefficient remains e. The first coefficients are those of sqrt(1-T'z) times the five-factor product product sqrt(1-yi*z). For j≥1 the latter has absolute z^j coefficient at most (A')^j/2. In each term at least one nonconstant binomial coefficient has absolute value at most 1/2, and the sum of the five-variable degree-j monomials is bounded by (A')^j.

Write delta=A'/T'≤1/256. The coefficient estimates for the terms of degrees 2,3,4 respectively are

    |S'(s)/T'² + 1/8| ≤ delta/4 + delta²/2,
    |S(s)/T'³ + 1/16| ≤ delta/16 + delta²/4 + delta³/2,
    |e/T'⁴ + 5/128| ≤ delta/32 + delta²/16 + delta³/4 + delta⁴/2.

They imply S'<−125 T'²/1024, 63 T'³/1024<|S|<65 T'³/1024, and 39 T'⁴/1024<−e<41 T'⁴/1024. Consequently (e S'−S²)/T'⁶ > (39·125−65²)/1024²=650/2²⁰.

Put Y=sqrt(G(s))>0. The arithmetic-geometric mean bound gives Y/T'³ ≤ (A'/(5T'))^(5/2)<1/65536. Also

    |Y'|/T'² ≤ 5 A'²/(32 T'^(3/2)) + Y/(2T'³) < 1/256.

Indeed, the logarithmic derivative sums the reciprocals of the six positive distances. For each one of the five small distances, sqrt(product yi)/yi ≤ (A'/4)² since yi≥1. The displayed upper bound uses T'³≥4096 A'⁴. In particular S±Y never vanishes. The sign of f'_± is the sign of (S±Y)²−e(S'±Y'). Relative to S²−e S', the error divided by T'⁶ is bounded by

    2(65/1024)/65536 + 1/65536² + (41/1024)/256 < 650/2²⁰.

Thus both f'_± are negative. A fixed rho has at most one preimage under each, so F has at most two distinct roots in [-1,0]. Three distinct integer slopes would supply the three roots -1/a,-1/b,-1/c in that interval. This proves the sixth-input bound.

For each remaining integer T the coefficient vector (F0,F1,F2,F3) is quadratic in rho and therefore belongs to a rational linear hyperplane h. The positive leading-coefficient argument for the translated elementary symmetric functions in the previous packet bounds the smallest integer slope. For each of its finitely many values, at most two rational rho occur by the displayed branch formula (or by the original fixed-sextuple formula when a denominator vanishes). The other two slopes are determined by F. This yields an effective finite algorithm.

## Grouping the sixth inputs

The entries of h can themselves be chosen as polynomials in T by signed maximal minors of the three column vectors of contact coefficients. Divide out their polynomial gcd. The resulting vector still annihilates the contact coefficients at every specialization by a polynomial identity. For a=b=c=1 shifted by separate nonnegative variables, the four coefficients are h0+3h1+3h2+h3, h1+2h2+h3, h2+h3, h3. If their signs agree, with a nonzero constant in that sign, the hyperplane misses every positive integral slope triple. The free_slopes.py script uses exact univariate real-root isolating intervals to group all positive integers T with the same signs. It explicitly reports any remaining computational budget exclusions.

A second independent elimination keeps two possible slopes a,b fixed. Write p_a=128 a³ S(-1/a), E=128e, and Y_a²=128² product(1+a x_i). Equality of the two contact parameters gives the biquadratic equation

    (a-b)(Y_a-p_a)(Y_b-p_b) - E a⁴ b (Y_b-p_b) + E a b⁴ (Y_a-p_a) = 0

for some signs of Y_a,Y_b. Its norm down to Q(T) is a polynomial of degree at most 24. The fixed-slope script isolates all its positive integer roots, validates the original signed equations, and checks each possible third slope. Degree loss and an identically zero elimination polynomial are handled separately. Six rational mixed-slope controls recover each chosen mark as the unique positive integer root after that mark is removed from the sextuple.

## Exact exclusions for all twelve published examples

The original input list is preserved in the W10 published/table.json ledger, SHA-256 f849219be4fed6abbbd1acce7ef7c2229bff599128cdf996452d6712b3c4d7a3. Dujella's problem list attributes these twelve models to their respective discoverers. The present result uses the five inputs of each original model as interpolation marks, allows all three positive integer coefficients to change, and excludes adding any sixth positive integer in the double-contact interpolation chart. It gives no exclusion on a general cubic passing through those prescribed five and an additional positive integer. [Dujella, *Open problems on Diophantine m-tuples and elliptic curves*, Problem 1.5](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf)

The supplementary test below matters because the largest fifth input exceeds 2·10²³. Work with exact integer arithmetic on rectangles in u=−s and T. If F has three roots in [-1,0], two lie on the same sheet f_±. The sheet either has a pole in the interval or is differentiable between these two points. Define

    K=S²−G,
    B=4G (S²+G−e S′)² − (4SG−e G′)².

Here primes mean s derivatives. If K has no zeros then neither sheet has a pole. By Rolle's theorem the repeated level on one sheet forces its derivative to vanish at some interior point. Multiplying its numerator by that of the other sheet yields B/(4G). Therefore if K and B are both everywhere nonzero on a rectangle with 0≤u≤1, every T in that rectangle is excluded. The code accounts for the reversal in the derivative when it sets u=−s.

For a polynomial in u of degree d, its k-th Bernstein coefficient on [0,1] is the sum of its power coefficients c_i multiplied by binom(k,i)/binom(d,i) over 0≤i≤k. The stored values differ by a common positive integer from these numbers. They are polynomials in T. On a T-interval [l,h], the power coefficients of (1+w)^d·p((l+hw)/(1+w)) test their signs on the entire interval. Equal strict sign for all resulting coefficients of K, and separately for those of B, proves nonvanishing. Mixed signs preserve the interval or trigger subdivision. Returning a mixed-sign interval early permits additional candidates and cannot exclude any.

The same Bernstein arithmetic encloses the four coefficient-hyperplane signs. At fixed T the signed hyperplane coefficient vector is recovered and checked directly against its three generating columns. The exact checks include square integrality after division by F(0). The 11 cases in combined-first11.jsonl completed with no target. A separately implemented one-variable root-isolation routine and direct full slope enumeration checked the historical six of those eleven, using 2,998,586 least-slope tests without the two-variable Rolle exclusion.

For the final Sadowski example take the five marks 9932,18704,39729,189881,222743219182025507229956. The hyperplane and two-variable Rolle certificates leave just two intervals. On each, a second coefficientwise Bernstein sign test with the lower slope shifted from 1 to 4 excludes min(a,b,c)≥4. For a=1 the product of the five factors is 9933 times a square, so 1+T must be 9933 times a square. Exact integer square roots give empty ranges of possible square roots. For a=2 and a=3, the products of the proven small primes with odd exponent divide 1+aT; the two resulting arithmetic progressions are empty in both intervals. Every primality assertion used in this sieve is checked by trial division and every valuation by exact division. The recorded divisors are 123891593281479245 and 5339895658279450753999984793463967. The previous narrow fixed-slope computation is also preserved as a separate check.

## Replay

Run in this directory, with the adjacent Campbell source and the upstream input ledger at ../../published/table.json.

```sh
python -B sixth.py control > controls.json
python -B sixth.py published > published.jsonl
python -B free_slopes.py published 0 500000 > free-complete.jsonl
python -B combined.py 1000000 > combined-first11.jsonl
python -B last_complete.py > last-complete.json
```
