# The three constant-digit limits and the next nonzero index coefficient

Let P be a rational polynomial of positive degree d and leading coefficient α>0. Work only with exponents k for which P(10^k) is a natural number. Multiplying α by a power of ten merely shifts the limiting input decimal point by an even number of positions. Normalize α into [1,10) when listing its possible values.

Set X=10^k and let m=T(P(X)). When the decimal expansion of α²/2 is nonterminating, let K be the real number obtained by applying the adjacent-difference rule to its infinite significant digit stream, putting each difference in the position of the less significant of its two input digits. If the first significant digit is at position j, then
$$
K=10^j\sum_{i\ge1}|a_i-a_{i-1}|10^{-i}.
$$
For example the constant stream 8,8,8,… has K=0.

Because m/X^(2d) tends to α²/2, each fixed number of leading digits of m eventually matches that stream. Nontermination excludes a decimal endpoint at every finite digit position. Bounding the remaining difference digits by 9 proves D(m)/X^(2d) tends to K. A rational input stream is eventually periodic, so K is rational.

The polynomial stabilization and square-value results in RIGIDITY.md now give two alternatives for an infinite family. If K>0, then the stabilized polynomial 8D(m)+1 has degree 2d and positive leading coefficient 8K. That coefficient must be a rational square. The other possibility is K=0.

## Exact classification of K=0

An infinite nonterminating stream has K=0 exactly when all its significant digits equal the same digit b in {1,…,9}. Consequently α²/2=(10b/9)10^s. Under 1≤α<10 only s=-1,0,1 are possible. For s=-1, rational squareness requires 2b to be an integer square and the size constraint leaves b=8. For s=0 it requires 20b square and gives b=5. For s=1 it requires 200b square and the size constraint leaves b=2. The normalized values are respectively 4/3, 10/3 and 20/3.

## Exact degree after the leading digits cancel

The following restriction holds for any positive rational leading coefficient, at any scale, that gives one of those three constant-digit streams. In particular it is independent of any finite denominator census.

Write P(X)+1/2 = α X^d + β X^j + lower terms, with j<d and β nonzero. Then along every stable class of admissible k the polynomial giving D(T(P(X))) has degree **exactly d+j**.

To prove the assertion put e=d+j and m=T(P(X))=(P(X)+1/2)^2/2−1/8. Let b be the constant leading digit and L the length of m. For large k, L=2dk+ℓ with a fixed integer ℓ, and α²/2=b·10^ℓ/9. Hence 9m−b10^L has leading term 9αβX^e. If d_i is input digit i from the units and d_0 its last digit, the telescoping identity is
$$
9m=b10^L-d_0+10\sum_{i=0}^{L-2}(d_i-d_{i+1})10^i.
$$
In particular |9m−b10^L|≤9+10D(m), so D(m) is bounded below by a positive constant times X^e for large k.

For the upper bound use the integer repdigit R=b(10^L−1)/9. There is a constant C with |m−R|≤C·10^(ek). Choose h≥1 fixed with C·10^(ek)<(10^(ek+h)−1)/9 for all sufficiently large k. The lower ek+h digits of R are a repdigit ending in b. Here b∈{2,5,8}, so the low part and its complement up to 10^(ek+h) both exceed |m−R|. Adding m−R cannot change any digit above those ek+h positions. Thus all higher digits of m still equal b and D(m)<10^(ek+h). This proves both bounds. Polynomial stabilization makes e the degree, as claimed.

If P(X)+1/2 has only its top monomial, then P(10^k) fails to be an integer for sufficiently large k: each of the three possible α has denominator divisible by 3 in lowest terms, and 10 is a unit modulo 3. Otherwise an infinite family requires d+j even. Indeed, on each stable class R₁(X)=8D(T(P(X)))+1 has R₁(0) nonzero. Its integer values at X=10^k show the constant of the stabilized D-polynomial is a 2-adic integer, by taking the 2-adic limit. Thus R₁(0) is a 2-adic unit. By RIGIDITY.md an infinite square family forces R₁ to be a square in Q[X], which has even degree.

One can apply the parity test after removing the common divisor of all positive exponents of P. Equivalently replace X^g by Y and restrict Y to 10^(gk). In particular, **none of the three constant-digit rays admits an infinite family with input index P(X)=αX^d+β for any d≥1 and rational β**. In Y=X^d the only possible lower term of P+1/2 has degree zero, so the transform would have degree one.

The earlier W53 work proved restrictions on degree and on normalized leading magnitudes for specific polynomial constructions. The degree argument here uses only the leading run, the exact telescoping identity, and the unrestricted polynomial-index rigidity theorem. These are necessary conditions on proposed constructions and do not settle unrestricted infinitude.
