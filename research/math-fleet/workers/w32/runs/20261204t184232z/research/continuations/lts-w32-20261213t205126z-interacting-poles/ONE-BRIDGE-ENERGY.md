# One outlying reflection: actual-palette energy obstruction

This is a further consequence of INTERACTING-MAPS.md and the full-square primitive-word estimate in the earlier AP-POLYNOMIAL.md. It applies at integer evaluation heights sufficiently large for exact norm-polynomial decoding, to arbitrary disjoint submasks of the private CRT square product; it is not a root theorem.

Let b >= 2, Q_j=(X-a_j)(X-b_j) have disjoint real anchor pairs, and all but at most one Q_j be invariant under X -> 2c-X. Local digit squares have side q_j >= 2. Assume the CRT coprimality and injective digit and difference-word encoding conditions from INTERACTING-MAPS.md. Write U=product_j q_j^2, and delta_A=|A|/U, delta_B=|B|/U for the two disjoint masks. Let K count the ACTUAL distinct squared cross-distances. Define

eta_b = 4^(-floor(b/2)) + 289*(2/3)^b + 2304*4^(-ceil(b/2)).

For b>=4 and delta_A delta_B >= 2 eta_b, we have

K/U >= (delta_A delta_B)^2 (9/8)^b / 16.

Proof. Actual equal labels decode to equal polynomial norms; evaluation at each anchor gives equal local squared norms, hence equal active support. Let s be the support size (nonzero since A and B are disjoint). Restrict attention to primitive Gaussian difference words (gcd of nonzero digits is a unit).

* If the bridge is active, the reflection-subtraction proof in INTERACTING-MAPS.md gives equality of the full digit Gram matrix. Two planar realizations of a Gram matrix differ by an orthogonal transformation. In complex notation it is multiplication by a unit-modulus scalar, with optional conjugation. Gaussian Bezout applied to the primitive digits shows that this scalar must itself be a Gaussian integer, hence one of four units. Therefore at most eight primitive words lie in the label, including rank-one cases (where the same upper bound holds). For s=1 at most four occur.
* If the bridge is absent or inactive, all active quadratics are linear in Y=(X-c)^2. Their private partial-fraction numerator has degree at most s-1 in Y. Equality of norm polynomials in X implies equality in Y because substitution of the nonconstant polynomial Y is injective. The ordinary spectral-factor allocation count is at most 2^(s-1), up to constant phase. Each allocation has at most four primitive digit words by Gaussian Bezout. This counts actual words rather than arbitrary formal assignments.

In either case at most 4*2^s primitive words occupy a label. The primitive-word estimate cited above says that at most eta_b U^2 ordered pairs in the entire product square are nonprimitive. Thus at least |A||B|/2 mixed edges in the masks are primitive.

For a word d let r(d) count its mixed edges. By Cauchy-Schwarz inside an actual label L, the square of its primitive edge count is at most 4*2^s times the sum of r(d)^2 over its primitive words. Summing over labels and bounding mixed word multiplicities by full-square multiplicities gives

sum_L m_L^2 <= 4 product_j [q_j^4 + 2(E(q_j)-q_j^4)],

where E(q)=((2q^3+q)/3)^2 is the ordered difference energy of the full local q by q square. Indeed the zero word has squared multiplicity q^4 and each nonzero word contributes weight two. For t=1/q^2 in (0,1/4],

[q^4+2(E(q)-q^4)]/q^6 = 8/9 - t/9 + 2t^2/9 <= 8/9.

Cauchy-Schwarz across the actual labels now gives

K >= (|A||B|/2)^2 / [4 U^3 (8/9)^b],

as claimed.

For balanced masks of density delta=n/U, this yields K/n >= delta^3 (9/8)^b/16. In particular fixed positive densities are excluded as b grows. Even delta >= exp(-alpha*b) for any fixed alpha < log(9/8)/3 is eventually in the theorem's range: the slowest term of eta_b decays as (2/3)^b, strictly faster than exp(-2alpha*b). The bound then grows exponentially in b. For fixed H and densities bounded away from zero the same conclusion holds for n versus floor(n/H); this does not uniformly address arbitrary accuracy-dependent H and arbitrarily sparse masks. It does not treat fixed b with growing q, exceptional low evaluation heights, or two active bridges. The general resultant budget restricts only independent spectral switches and is not a substitute for this full-label argument.

Review checks: equality of supports is obtained from the actual label under exact polynomial decoding, not assumed from a modular envelope; the primitive estimate is for ordered full-product pairs, not uniform difference words; no independence is imposed on A or B; and both Cauchy-Schwarz steps use actual mixed edge multiplicities. The ordinary argument has not been fully formalized in Lean. No claim of a balanced-root proof.
