# Rank of the anti-invariant part of the coefficient-two plane quintic

Let C denote the smooth projective curve given by F(y)=2F(x), where F(s)=s(s²−1)(s²−4). The involution σ sends (x,y) to (−x,−y). Its quotient D is the genus-two curve with z²=9t⁶+32t⁵−100t³+32t+36. The identity component of the kernel of the Jacobian norm to D is a four-dimensional Prym variety A.

The rational classes [P−σP] for P=(1,0),(1,1),(1,−1),(1,2) are independent in A. At 7 and 11 the subgroup they generate has full-dimensional closure in A over the corresponding local field. In particular the rank condition rank A(Q)<4 cannot provide a relative linear Chabauty proof on C. The calculation gives a lower bound of 8 for rank Jac(C)(Q) when combined with the independently established quotient rank 4. It supplies no upper bound for either A or Jac(C), and no new exclusion of an integral center direction.

## Finite models and the multiplier

The smooth plane quintic has genus six. At the five points at infinity its homogeneous leading equation has separable roots y⁵=2x⁵ at both primes. Affine singularity would force a common critical value after scaling by two. The resultant of the two critical derivative conditions on the affine equation has prime divisors exactly 2, 3, 5 and 509. The involution has precisely six fixed points, the origin and five points at infinity. Its quotient map is ramified and the differences are images of 1−σ, so lie in A. At these good odd primes the corresponding map and Prym have good reduction.

Let N be the order of A over the residue field. From point counts on both curves over extensions of degrees one through four, the power sums for Frobenius on A are #D−#C. Newton identities followed by the functional equation in degree eight give N=10942 for p=7 and N=32349 for p=11. The complete counts and polynomials appear in orders.txt. Independently, the divisor charts directly check that all four classes multiplied by the stated N reduce to zero, which also suffices for the tangent argument.

## Exact divisor arithmetic over the local ring

Work over Z/p². Write D₀ for the degree-15 divisor cut out by x(x−3)(x−4)=0. The module Vⱼ=L(jD₀) is represented by polynomials of total degree at most 3j, with powers of y less than five, using the common denominator (x(x−3)(x−4))ʲ. This follows from the plane hypersurface sequence and reduction by its monic quintic equation in y. A class [B−D₀] is represented by the complete subspace W_B=L(2D₀−B), with B an effective relative divisor of degree 15. For a grid point P used in the calculation, B=P+D₀−(0,0) represents [P−(0,0)]. The code imposes the whole two vertical line schemes at x=3 and x=4, the other four simple points at x=0 and the point P. This also works for σP. The class of a difference is independent of the basepoint.

For inputs B and B′ the product W_B W_B′ spans L(4D₀−B−B′). Division of spaces by V₁ yields T=L(3D₀−B−B′). For a primitive member f of T, let B″ be its residual zeros in the displayed linear system. The space of v∈V₂ such that vT is contained in fV₂ is W_B″. Consequently [B″−D₀]=−[B−D₀]−[B′−D₀]. This gives the group operation used by the signed binary scalar multiplication.

All product equalities use complete linear series of degrees at least 2g+1. The multiplication map for two such series is onto. The divisors tested by the space-division operations are characterized by divisibility against a basepoint-free complete linear series. The same arguments hold on these lifts to Z/p² by reduction and Nakayama. The program asserts the expected module ranks, requires unit pivots in all linear-algebra steps and rejects nonzero nonunit remainders. All fixed-size integer operations in the small polynomial bases here fit signed 64-bit integers. The divisor arithmetic is a specialization of Khuri-Makdisi’s linear-algebra algorithms. [Khuri-Makdisi, Mathematics of Computation 73, 2004](https://doi.org/10.1090/S0025-5718-03-01567-9)

## A common chart for the tangent vectors

Fix the degree-nine divisor E on nine distinct grid points listed in the receipts. For a representative B near the identity class, decompose the divisor of the sole section in L(2D₀−B−E) as B+E+R, where R has degree six. At the identity this linear system has rank one modulo p, explicitly checked. Riemann–Roch then gives vanishing H¹. Hence the same construction varies regularly in a neighborhood of the identity, independently of the effective representative B. It is the local inverse Abel chart for the degree-six divisor class 2D₀−B−E. The subspace L(2D₀−R) is retrieved by multiplying L(2D₀−B) with L(2D₀−E) and taking the indicated space divisions; the auxiliary complete series L(3D₀−B−E) has degree 21. A fixed Grassmannian coordinate chart gives one differentiable map on all four classes. Its kernel basis has the identity on the same free columns, using the specified pivot order.

If W is the resulting coordinate array and W₀ its value at the identity, the array (W−W₀)/p modulo p is the differential applied to the first formal layer of the original divisor class. Taking four columns gives determinants 1 modulo 7 and 10 modulo 11. Each replay also checks the full arrays add for three independent additions, including doubling. Thus the four classes multiplied by N have independent images in the first formal reduction layer. The formal logarithm at each good odd prime has the identity as its linear term; the four logarithms over the local field are independent. This proves the rank and closure assertions in the opening paragraph.

## Reproduction

With Python 3, NumPy and PARI/GP 2.17.2, run the following commands from this directory.

    gp -q -s 500M orders.gp | cmp - orders.txt
    python3 plane.py 7 | cmp - tangent7.json
    python3 plane.py 11 | cmp - tangent11.json
    sha256sum -c PRYM_SHA256SUMS

The separate root7_rank.m is a Magma input for a different elliptic rank computation. It provides no input to this certificate.
