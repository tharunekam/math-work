# Coefficient three has genus-two Jacobian rank four

Let \(F(c)=c(c^2-1)(c^2-4)\). For a nonzero center \(c\), put \(t=d/c\). The equation \(F(d)=3F(c)\) gives

\[
(t^5-3)c^4-5(t^3-3)c^2+4(t-3)=0.
\]

Its discriminant as a quadratic in \(c^2\) is \(D(t)=9t^6+48t^5-150t^3+48t+81\). The change \(X=3t, Y=9z\) on \(z^2=D(t)\) gives the smooth curve

\[
C:\quad Y^2=H(X)=X^6+16X^5-450X^3+1296X+6561.
\]

For its Jacobian \(J\), the Mordell–Weil rank is **4**, the true 2-Selmer dimension is **4**, and \(\Sha(J/\mathbb Q)[2]=0\). The fake 2-Selmer dimension is **3**. These results concern the auxiliary Jacobian. Rational points of the original plane equation must still satisfy the separate square-center and interval conditions.

## The global calculation

Throughout, a squareclass is multiplicative modulo squares. The fake map further identifies classes differing by a scalar in the ground field. Write \(L=\mathbb Q(\theta)\) with \(H(\theta)=0\). The model is monic with two rational points at infinity \(O_+,O_-\), distinguished by the limit of \(Y/X^3\). Its integral discriminant has prime support \(2,3,5,499\), so the Jacobian has good reduction outside these primes. Include the real place in \(S\).

Poonen–Schaefer, Propositions 12.5, 12.6, 12.8 and 13.1, place the fake Selmer group in the norm-square subspace of the quotient unramified outside \(S\). In this example take the full squareclasses of \(L\) with even valuations outside \(S\), modulo rational \(S\)-classes. Indeed every rational fractional ideal is principal, so multiplying by a rational scalar realizes the uniform parity shifts allowed in Proposition 12.5. Conversely, outside \(S\) the local ramification indices in \(L\) are all one, so a rational scalar relating two such classes has even valuation there. The rational quotient has generators \(-1,2,3,5,499\). [Poonen and Schaefer, *Explicit descent for Jacobians of cyclic covers of the projective line*](https://math.mit.edu/~poonen/papers/descent.pdf)

The certified field polynomial is \(u^6-2u^5-5u^4+20u^3-25u^2-22u+114\), with \(\theta=-(u-1)^2\), signature \((2,2)\), discriminant \(898200000\), class number one, and twelve finite primes over \(S\). Full PARI `bnfcertify` returns one. Principalization of the ideal square outside \(S\) shows that every unramified squareclass has an \(S\)-unit representative. The complete \(S\)-unit basis modulo squares has dimension \(2+2+12=16\). Rational signs and the four rational valuations detect all norm squareclasses of these units. The norm matrix has rank four and the rational scalar classes have rank five. They lie in the norm kernel since \([L:\mathbb Q]=6\). The global upper space has dimension \(16-4-5=7\). The transcript records all sixteen norm columns, five scalar columns and seven basis elements of the quotient. The verifier exhausts all \(2^{16}\) masks before taking the quotient.

## Full local images at the four finite primes

Let \(P_0=(0,81)\). For any point \((X,Y)\) used below, the fake image of \([(X,Y)-P_0]\) is the class of \(X-\theta\), because \(-\theta\) is a square and both points avoid the branch divisor. This produces actual Jacobian classes over the specified local field. Given the irreducible factor degrees of \(H\) over \(\mathbb Q_p\), the number of rational two-torsion elements is \(1+\binom{n_1}{2}+n_2\), where \(n_i\) counts degree-\(i\) factors. In genus two the 15 nonzero geometric two-torsion points correspond to the 15 unordered pairs of branch roots. A stable pair is a pair of fixed roots or a conjugate orbit of size two.

For an abelian surface over \(\mathbb Q_p\), the size of the quotient by doubling is \(\#J[2](\mathbb Q_p)\) for odd \(p\) and four times this at \(p=2\). Indeed the formal group on a sufficiently small open subgroup is isomorphic to \(\mathbb Z_p^2\), and the quotient by this subgroup is finite. The kernel/cokernel ratio of doubling on a finite group is one. This bounds the dimension of the fake local image from above without any assumption on the local fake-map kernel. The following rational abscissas attain each bound modulo the full rational scalar group. Square tests on \(H(X)\) give a point on \(C(\mathbb Q_p)\) in every row.

| Prime | Factor degrees | Local fake dimension | Witness abscissas | Global classes remaining cumulatively |
| --- | --- | ---: | --- | ---: |
| 2 | 2, 4 | 3 | −1, 2, −2 | 16 |
| 3 | 1, 2, 2, 1 | 2 | 3, −3 | 8 |
| 5 | 5, 1 | 0 | Empty basis | 8 |
| 499 | 1, 2, 1, 2 | 2 | 1, −1 | 8 |

At each local field factor the code records valuation parity and the squareclass of the normalized unit using an exact valuation-one uniformizer. At odd primes the unit is tested in the residue field. At a dyadic place with ramification index \(e\), use the full multiplicative group modulo \(\mathfrak p^{2e+1}\). Every unit congruent to one at this precision is a square by Hensel's lemma, so parity in each cyclic factor of even order detects the complete unit squareclass. The rational scalars are generated locally by \(-1,2,5\) at two, and by the rational prime and a residue nonsquare at odd primes. At infinity the signs of every global column at the two real embeddings coincide, hence each column is a scalar modulo squares. The eight remaining 7-bit masks are \(0,4,8,12,18,22,26,30\).

## Three global classes and the even-degree kernel

Three global points produce a basis of the eight remaining classes. The mask refers to the ordered seven-generator quotient basis in `local.txt`. The rational scalar and sextic field square root in each `CONTROL` line give an exact equality between \(X-\theta\) and a scalar times the product of the displayed basis elements times a square. The Python verifier multiplies these identities as rational polynomials modulo the degree-six field polynomial.

| Slope \(t\) | Point \((X,Y)\) | Mask of \([(X,Y)-P_0]\) |
| ---: | --- | ---: |
| −1 | (−3, 108) | 4 |
| 1 | (3, 54) | 26 |
| −2 | (−6, 135) | 18 |

All eight are therefore globally realized; any local conditions at additional primes hold for these classes. The factor degrees at 7, 11 and 23 are respectively \((6),(1,5),(1,2,3)\), at primes of separable reduction. Thus the Galois action is transitive, and its 5-cycle precludes block systems of blocks of size two or three. The cube of a permutation of cycle type \((1,2,3)\) is a transposition. The graph of conjugate transpositions has a nonempty edge set and its connected components form a block system, so it is connected. Its transpositions generate \(S_6\). In particular \(J[2](\mathbb Q)=0\). The roots have neither a proper rational odd-degree factor nor an invariant unordered partition into conjugate triples.

Poonen–Schaefer Theorem 11.3 now gives an order-two kernel of the fake map on \(J(\mathbb Q)/2J(\mathbb Q)\), generated by the infinity divisor \(O_++O_--2O_+=O_--O_+\). Theorem 13.2 applies because \(O_+\) is rational at every place. It gives a surjection from the true 2-Selmer group onto the fake group with kernel of order two by the same factor criterion. Thus the three finite divisors and \(O_--O_+\) span \(J(\mathbb Q)/2J(\mathbb Q)\) of dimension four. The true 2-Selmer group has the same dimension. The Kummer exact sequence gives \(\Sha[2]=0\). Since there is no rational two-torsion, the rank is four, and these divisors generate a subgroup of finite odd index. The odd index itself has not been calculated. [Poonen and Schaefer, Theorems 11.3 and 13.2](https://math.mit.edu/~poonen/papers/descent.pdf)

## Reproduction

From this directory, with PARI/GP 2.17.2 available, run `python3 verify.py --gp /path/to/gp`. The driver requires empty GP stderr and compares the entire arithmetic calculation with the frozen transcript before checking the independent rational-polynomial and binary-linear-algebra calculations. Run `python3 verify.py` for the standard-library replay of the transcript. The expected output for each command is `proof.json`; verify the files with `sha256sum -c DESCENT_SHA256SUMS`.
