# An obstruction at 11 for isolated decimal digits

Let T(n)=n(n+1)/2 and let D concatenate the unsigned differences between consecutive decimal digits. Call a positive integer isolated when in each adjacent pair of digits at least one digit is zero.

For every nonconstant rational polynomial P, there are only finitely many integers k≥0 for which P(10ᵏ) is a natural index, X=T(P(10ᵏ)) is isolated, and D(X) is triangular. The same finite-hit result holds for every fixed unbounded synchronized decimal word template with an arbitrary finite number of pumping blocks, whatever their widths. In particular the language of all isolated ordinary triangular inputs with triangular difference outputs contains no infinite context-free sublanguage. The finite-hit result does not bound the ordinary isolated pairs outside a fixed template.

## The local norm equation

If X has L decimal digits, leading digit a and units digit c, write its digits as xᵢ, units first. Then |xᵢ₊₁−xᵢ|=xᵢ₊₁+xᵢ at every edge of an isolated word. Summing the resulting L−1 terms with their place values gives

    10D(X) = 11X − c − a·10ᴸ.

This includes one-digit positive X, for which both sides vanish. Consequently, if X=T(n), D(X)=T(m), U=2n+1 and V=2m+1, then

    11U² − 10V² = (1+8c) + 8a·10ᴸ.                         (1)

Both coefficients on the right are units at 11. Indeed 1≤a≤9. Also a triangular number ends in 0, 1, 3, 5, 6, or 8 (inspect n mod 20), so c is never 4, the only decimal digit with 1+8c≡0 mod 11.

## A polynomial lemma

Suppose A,B are nonzero rationals with 11-adic valuations zero and j>0. The equation

    11U(X)² − 10V(X)² = A Xʲ + B

has no solution in rational polynomials U,V. For a nonzero rational polynomial let its Gauss valuation be the least 11-adic valuation of its coefficients. It is additive under multiplication: remove the smallest power of 11 from each factor and reduce modulo 11, where the product of their two nonzero polynomials stays nonzero. The two terms on the left have valuations of opposite parity. The right side has Gauss valuation zero, so V has valuation zero and U has nonnegative valuation. The same reduction is immediate if one of U,V vanishes. Reduction modulo 11 makes the binomial on the right an exact square in the polynomial ring over the field of 11 elements, since −10≡1. Let G be the proposed square root after reduction. Its constant coefficient g₀ is nonzero. If i is the least positive exponent with nonzero coefficient gᵢ, the coefficient of Xⁱ in G² is precisely 2g₀gᵢ, nonzero in characteristic 11. The binomial therefore forces i=j. But deg(G²)=2deg(G)≥2i>j, a contradiction. This coefficient argument works regardless of the 11-adic valuation of the exponent.

For a bounded amount of digit overlap, the exact general identity has the additional term 160∑ᵢ min(xᵢ,xᵢ₊₁)·10ⁱ on the right of (1). If this overlap sum is a fixed B₀, the same proof applies whenever 11∤1+8c+160B₀. These tests leave open inputs for which that divisibility holds.

## Why an infinite template forces the polynomial identity

Use the power-of-ten square-values lemma from W125's polynomial/RIGIDITY.md: a rational polynomial R which takes nonzero rational square values on infinitely many powers of ten has the form γXᵉB², with e=0 or 1. If R=1+8H with H(10ᵏ) integral on this infinite subsequence, linear continuity at zero in the 2-adics gives H(0) integral in the 2-adics, so R(0) is nonzero. Then e=0, and any one nonzero square value forces γ to be a rational square. This is the sole deep input in the finiteness argument. The preceding polynomial lemma is elementary.

For the index family take infinitely many alleged isolated hits, keep fixed a,c, and let d=deg P. The digit length stabilizes to L=2dk+s for an integer s: X/10^(2dk) tends to a positive constant, and when that constant is a power of ten the sign of the difference is eventually fixed by the polynomial. The positive sequence is unbounded. Put M(X)=P(X)(P(X)+1)/2 and H(X)=(11M(X)−c−a·10ˢX^(2d))/10. For every selected k, H(10ᵏ) is the actual triangular output by (1)'s digit identity. The preceding square-values lemma supplies a polynomial V with V²=1+8H. With U=2P+1 we obtain the forbidden polynomial identity.

For a synchronized canonical word U₀V₁ᵏU₁…VᵣᵏUᵣ with at least one nonempty pump, its decimal length is s+jk, j>0, and its integer value is a rational polynomial M(10ᵏ) by summing the geometric progressions. On an infinite set of isolated triangular pairs select the same two end digits a,c. Both M and H=(11M−c−a10ˢXʲ)/10 are integral and triangular on the selected powers. The same lemma now gives polynomial square roots U and V for both discriminants. Equation (1) is again impossible by the polynomial lemma. Finally, the context-free pumping lemma applied to an infinite language of canonical isolated pairs produces words uvᵏxyᵏz for all k≥1, with at least one nonempty pump, and strict growth in length. The synchronized conclusion excludes them.

There is a one-sided analogue. Suppose some fixed baseline r∈{0,…,9} and sign ε∈{−1,1} have xᵢ=r+εzᵢ with zᵢ≥0 and all adjacent z-products zero. Write z₀=|c−r| and ztop=|a−r|. Apply the digit identity to the deviations padded to length L and use ∑zᵢ10ⁱ=ε(X−r(10ᴸ−1)/9). The resulting equation is

    11ε U² − 10V²
      = (8ztop+88εr/9)10ᴸ + (11ε−10+8z₀−88εr/9).

Thus the same exclusions hold whenever a≠r and |c−r|≠4. The two coefficients respectively reduce to 8ztop and 1+8z₀ modulo 11; the sign on 11 makes no difference to parity of valuation.

## Exact finite search beyond the unrestricted census

For fixed length L, first and last digits a,c, equation (1) becomes x²−110y²=N, where x=11(2n+1), y=2m+1, and N=11(8a·10ᴸ+1+8c). A failed square condition mod 11 or an inert prime p with odd valuation in N excludes the case. Indeed 110 nonsquare mod p and p|x²−110y² imply p divides x and y, so valuations of the norm at p are even.

The remaining cases use explicit factorizations. With g=gcd(x,y), enumerate every g with g²|N and set M=N/g². The primitive pair x'=x/g, y'=y/g has gcd(y',M)=1, since a prime dividing them both would also divide x'. Consequently x'≡t y' modulo M for one root t²≡110 mod M. Generate every such root by computing both signs at each odd unramified prime, lifting by the simple derivative, and combining by CRT. At 5 or 11 the only root modulo p is zero and there are no roots modulo p². All our norms are odd. The trivial modulus one has a single lattice.

All possible primitive pairs for a given root lie in the rank-two lattice generated by (M,0),(t,1), of determinant M. Gauss basis reductions change the basis by integer unimodular transformations. Inverting the final basis on the four corners of the enclosing rectangle gives explicit inclusive integer ranges for both coordinates in this basis. The rectangle uses x≤11 floor(sqrt(8(a+1)10^(L−1)−7)), y≤floor(sqrt((xmax²−N)/110)), then divides each maximum by g. Directly test the recovered pair for the exact norm, the original digit bounds, both index parities, the original isolation condition and both triangular equalities. Every true pair occurs in this enumeration.

The search records all remaining factorizations and recursively verified Lucas–Pocklington primality certificates for their prime factors. The proof above uses only integer identities, finite loops and the stated primality criterion, and is independent of any implementation of a general Pell equation solver. The numerical replay records the actual completed layers separately.
