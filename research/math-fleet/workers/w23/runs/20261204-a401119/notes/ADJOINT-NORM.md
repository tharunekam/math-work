# A second uniform exclusion by adjoint trace slices: d=4q+5

Let q=2^m, m≥7, K=GF(q), L=GF(q²), and N(x)=x^(q+1). For f(x)=x^8N(x), the conic proof supplies a relative trace T for which the binary linear map A(h)=(T+1)h^8+h²+Th on K has at least eight zeros. Here T≠0: at T=0 the equation reduces to (h⁴+h)²=0, with at most four roots.

For the nondegenerate pairing (x,y)↦tr_K/F2(xy) the adjoint of A is

    A*(y)=((T+1)y)^(2^(m−3)) + y^(2^(m−1)) + Ty.

The formula follows by invariance of absolute trace under squaring, and the two linear maps have equal rank. Raising A*(y) to the eighth power shows that

    C(y)=T^8 y^8+y^4+(T+1)y

also has kernel of size at least eight. Fix any nonzero z in that kernel. Divide C(zh) by T^8 z^8. The coefficient of h^4 is c=z^4/(T^8 z^8); since h=1 is a root, the coefficient of h is c+1. Write c=U^4 using the bijectivity of Frobenius on K. Thus the kernel of

    B_U(h)=h^8+U^4 h^4+(U+1)^4 h

has size at least eight. Now take g(x)=xN(x)^4 on L. For Tr_L/K(x)=U, its normalized derivative is N(x)^4+(U+1)^4(x+1). Since N(x+h)=N(x)+Uh+h² for h∈K, the difference of its derivatives at x+h and x is exactly B_U(h). Relative trace is surjective: taking x in that slice proves δ(g)≥8. This proves that x^(4q+5), along with x^(q+9), cannot be four-uniform for any m≥7.

This transfer uses no assumption about the multiplicative order of the exponent and does not assert that g has exactly the same differential spectrum as f. Only a sufficiently large trace-slice kernel is transferred. The note is an ordinary proof, not a kernel result.
