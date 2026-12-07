# Finite-field degree of the original signed data

Let `D(x)` be the signed displacement on the 218 originally labelled nonzero vectors of rooted specimen 323, and let `lambda` be any nonzero linear functional over F3. In every linear identification of F3^7 with K = F_(3^7), an everywhere F3-valued polynomial on K interpolating `lambda(D(x))` has ordinary degree at least **1,092**. In the catalogue-coordinate power bases tested below, the minimum over all 312 presentations and all 2,186 projections is **1,486**, with either convention at the origin. These bounds concern scalar polynomials taking values in the prime field at every point of K.

## Bound for arbitrary linear identifications

Use the unique representative of a function on K of ordinary degree ≤ 2,186. Write an exponent e in seven ternary digits. The ordinary monomial X^e has ternary algebraic degree at most their sum because Frobenius powers of X are linear over F3. The previously proved quintic obstruction therefore forces at least one exponent of digit sum at least six.

The identity f³=f forces the exponent support to be closed under multiplication by three modulo 2,186. For positive powers choose reduced exponents in 1,…,2,186. This operation rotates the seven ternary digits. A digit 2 can rotate to the leading place, producing a supported exponent at least 2·729=1,458. If all digits are 0 or 1, at least six are 1. The largest rotation is at least 1111110 in base three, which equals 1,092. The bound applies after any linear change of basis because ternary polynomial degree is invariant under an invertible linear substitution.

## Catalogue-coordinate power bases

For every monic irreducible P of degree seven, interpret a catalogue point with digits x_j as the residue of the polynomial ∑x_j X^j modulo P. This specifies 312 field presentations. Their seven conjugate choices of a root have identical thresholds: the coordinate change is Frobenius, which permutes the support within each exponent orbit of an F3-valued function. Thus the table also describes the 2,184 elements outside F3 that can generate a power basis in a fixed field. It does not enumerate arbitrary linear isomorphisms of the catalogue vector space with K.

| Minimum ordinary degree | Projection–presentation pairs, free origin | Projection–presentation pairs, f(0)=0 |
| ---: | ---: | ---: |
| 1,486 | 10 | 6 |
| 1,488 | 54 | 16 |
| 1,498 | 153,686 | 54,854 |
| 1,552 | 528,282 | 622,782 |
| 1,570 | 0 | 4,374 |
| Total | 682,032 | 682,032 |

Every projection received an interpolant at its recorded threshold. These upper bounds only extend the known scalar labels, with no further geometric completion requirement.

## Exact interpolation spaces

Average a candidate polynomial with its reflection at −X. The resulting even polynomial has the same original labels at the 109 antipodal pairs and preserves its value at zero. For an even positive exponent e, the degree required for a nonzero F3-valued coefficient orbit equals the maximum of its Frobenius conjugate exponents. When this maximum is ≤ B, include the evaluation columns of Tr(a X^e) on the 109 representatives. A seven-element orbit permits arbitrary a in K and uses the seven polynomial-basis values of a. A singleton orbit contributes its ordinary prime-field monomial, since Tr(1)=7=1 in F3. A constant column is optional for free origin and is omitted when f(0)=0.

Let A be the matrix of these evaluation columns. Let Y contain the seven original output-coordinate columns. The map sending a functional lambda to the class of Y lambda modulo the column span of A has rank rank([A Y])−rank(A). Its kernel is the space of interpolable functionals. A dimension increase from u to v at an exponent adds exactly 3^v−3^u distinct nonzero functionals at that minimum degree. The saved results contain every dimension change for both origin conventions at every modulus.

## Independent verification

The JavaScript program enumerates quotient generators by their multiplicative cycles, computes field traces using seven Frobenius powers and performs elimination on ternary rows. The C++ program tests divisibility by all monic factors through degree three, computes products by polynomial convolution and reduction, obtains the trace from multiplication matrices, and performs separate packed-bit elimination. Both programs rebuild the signed values from the original nine rows and 36 triples. Their sorted streams agree on every one of the 1,294 rank changes. The SHA-256 of the 17,481-byte sorted stream is `8248efbe5b7318365e645baaa4acb0e76f13b94f0dc6b3e457647e1025113f6c`.

```sh
node field-presentation-ranks.mjs > /tmp/field-js.tsv
c++ -std=c++17 -O2 -Wall -Wextra -Werror verify-field-presentations.cpp -o /tmp/field-verify
/tmp/field-verify > /tmp/field-cpp.tsv
LC_ALL=C sort /tmp/field-js.tsv > /tmp/field-js.sorted
LC_ALL=C sort /tmp/field-cpp.tsv > /tmp/field-cpp.sorted
cmp /tmp/field-js.sorted /tmp/field-cpp.sorted
sha256sum /tmp/field-cpp.sorted
```

Frozen inputs and evidence are in `bare-sextic-certificates.json` at `01fcc23ca1aa0375c52ed08ba9911cc6ff05a722` and `field-presentation-thresholds.json` at `9e670df73f5baccdf0435870230a25844709d023`. The latter records the source pins and integer-coded moduli.
