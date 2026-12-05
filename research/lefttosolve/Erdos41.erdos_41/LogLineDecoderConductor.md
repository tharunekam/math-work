# Exact index of the five-site slope algebra

Write B=ℤ[X], R_j=1+X+⋯+X^(j−1), T=R₄−1, A=ℤ[R₄,R₁₄,R₃₃], and p=10716061. The additive quotient B/A is a three-dimensional vector space over ℱ_p. There are two distinct degree-three closed points over p whose evaluations are identified, and that is the only failure of the three slopes to generate B as a ring.

More precisely, take k=ℱ_p[t]/(J), where

    J(t)=t³+5971505t²+5980963t+9669951.

This is a field of order p³. Use the polynomials u₁,u₂ in [UniversalFiveLogLine.md](UniversalFiveLogLine.md) to define α=u₁(t), β=u₂(t) in k. Then

    A = {f ∈ ℤ[X] : f(α)=f(β)},
    B/A ≅ (k,+),    f mod A ↦ f(α)−f(β).

The conductor, meaning the largest B-ideal contained in A, is (p,m₁(X)m₂(X)), for the following monic lifts of the two residue polynomials:

    m₁(X)=X³+8712829X²+7666716X+10716060,
    m₂(X)=X³+3049345X²+2003232X+10716060.

In particular p is the smallest positive integer n for which nX belongs to A, and pB⊂A. Thus a single denominator p suffices to recover X with integer polynomials in the three slopes after scalar division. At p, every individual field representation still recovers its generator in the subfield by the splitting calculation in the five-site theorem.

## Lower index from the two residues

The polynomial J has no root in ℱ_p, as gcd(J,t^p−t)=1. The two roots α,β both generate k since T(α)=T(β)=t. Direct reduction gives m₁(α)=m₂(β)=0, so these are the distinct irreducible minimal cubics. The evaluation map B→k×k at (α,β) is onto by the Chinese remainder theorem. All three slope generators have equal evaluations at the two coordinates. Hence A is contained in the inverse image of the diagonal, an additive subgroup of index p³.

## Upper index from the same two integer determinants

Let C=ℤ[T]. Since X³=T−X−X², B is a free C-module with basis 1,X,X². Linear independence follows by comparing highest X-degrees modulo three. Pass to B/C≅C² by using only the second and third coordinates of each polynomial. Write u,v for the two-coordinate columns of R₁₄ and R₃₃, and u₂,v₂ for their squared elements. The previous proof puts

    F=det(u,u₂),   G=det(u,v),   H=det(v,v₂).

The 2-by-2 adjugate identity gives F C²⊂C u+C u₂⊂A/C. As F is monic of degree 12, the quotient B/A is an additive quotient of W² for W=C/(F), which is free of rank 12 over ℤ. In W² the matrix with columns u,v has integer determinant Norm_W(G), and the matrix with columns v,v₂ has integer determinant Norm_W(H). For completeness, the determinant of a matrix over W acting on W² over ℤ agrees with the norm of its 2-by-2 determinant. One can verify this after extending scalars to ℂ and simultaneously triangularizing the commuting multiplication operators of W. Equivalently use the primary factors of F over ℂ and the natural power filtration at each root, with multiplicity.

Both column images lie in the kernel of W²→B/A. Therefore the finite *order* of B/A divides each of |Norm_W(G)|, |Norm_W(H)|. Their gcd is p³ by the exact integer output of verify_five_log_line.mjs. The lower and upper indices agree, giving the claimed equalizer. Its conductor is the inverse image of the largest ideal of k×k contained in the diagonal. That ideal is zero, which gives the displayed (p,m₁m₂).

## All additional exponent positions

For any f∈B, the subring A[f] is either A or B. If f(α)≠f(β), multiplication by elements of A gives every value of k as a difference of evaluations because T maps to the same field generator at both points. The opposite case follows from the equalizer description. In particular an exponent j supplies an integral polynomial decoder exactly when R_j(α)≠R_j(β).

Both α and β, and also α/β, have multiplicative order

    L=p²+p+1=114833974071783 = 3·37·595411·1737523.

All four factors are prime. Repeated squaring verifies order L and excludes L/ℓ for each prime ℓ. Consequently the exceptional exponents j for which R_j fails to complete A depend only on j modulo L. They form a Sidon set in ℤ/Lℤ, including residues 0 and 1. Indeed R_j(α)=R_j(β) implies β^j=cα^j+d with c=(β−1)/(α−1) and d=1−c, both nonzero. If i+j=u+v modulo L with all four indices exceptional, the products of the α powers, and separately of the β powers, agree. Expanding the second equality and using the first gives equality of the two sums of α powers, because cd≠0. Equal sum and product in a field identify the unordered pair of α powers, and α has order L.

If there are e exceptional residues then e(e−1)≤L−1=p(p+1) by distinct nonzero differences. Thus at most p+1=10716062 out of all 114833974071783 residues fail. Every j>99 gives a true six-site B₃ row on appending it to {0,1,4,14,33}: different multiplicities of j in a triple cannot be compensated by the old terms, and equal multiplicities cancel. At least a fraction 1−(p+1)/(p²+p+1) of such extensions therefore yield the full integral decoder, simultaneously over all characteristics and extension degrees.

The [integer verifier](verify_five_log_line.mjs) also checks the cubic irreducibility, identified residue polynomials and exact multiplicative orders. Its [conductor receipt](receipts/log-line-conductor.json) records the integer outputs. These computations concern a finite obstruction to power-line charts.
