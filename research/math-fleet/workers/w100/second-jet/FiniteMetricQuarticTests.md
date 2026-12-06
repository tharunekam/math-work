# Detecting first jets with prescribed Euclidean metrics

Fix real lower tensors \(C\in\operatorname{Sym}^3E^*\) and \(J\in E^*\otimes\operatorname{Sym}^3E^*\), with \(C\ne0\). Write \(d=\dim E\). In a fixed coordinate basis put \(F_i(x)=C(x,x,e_i)\) and
\[
 D_i(x)=5J_{e_i}(x,x,x)-2J_x(x,x,e_i).
\]
Taking the inner product of the original quartic with \(x\), using the Euclidean metric whose inverse in these coordinates is \(A>0\), gives the scalar polynomial
\[
 D(x)^t A F(x)=0.
\]
Indeed the first and third terms have the same cubic contraction with coefficients \(2\) and \(-4\). This calculation concerns the same two lower tensors for every choice of metric.

If \(D=0\), then \(J=0\). First put \(v=x\) in \(5J_v(x,x,x)=2J_x(x,x,v)\) to obtain \(J_x(x,x,x)=0\). Differentiating that zero quartic along \(v\) gives \(J_v(x,x,x)+3J_x(x,x,v)=0\). The two scalar equations force both terms to vanish. Polarization in the last three inputs finishes the argument.

## A finite, uniform test

For \(t=0,\ldots,2d-2\) set \(v(t)=(1,t,\ldots,t^{d-1})\) and \(A_t=I+v(t)v(t)^t\). These \(2d-1\) positive integral inverse metric matrices suffice for every nonzero cubic. For fixed real \(x\) with \(F(x)\ne0\), vanishing of all scalar quartics would make
\[
  (D(x)^t v(t))(F(x)^t v(t))+D(x)^tF(x)
\]
zero at \(2d-1\) distinct points. Its degree is at most \(2d-2\), so it vanishes identically. If \(D(x)\ne0\), both factors in the first term are nonzero polynomials. Their product cannot be constant unless both are constant. In that case both vectors are nonzero multiples of the first coordinate vector, and the displayed expression is twice their nonzero product. This contradiction gives \(D(x)=0\). The set \(F(x)\ne0\) is dense, so \(D\) vanishes identically and \(J=0\).

In particular a connected \(C^1\) lower cubic field satisfying the quartic for this fixed finite metric family is constant. At every point with nonzero field value the first jet vanishes by the proof. On the interior of the zero-value set it vanishes by local constancy, and continuity of the derivative covers its boundary.

If \(C\) has full support, the \(d\) diagonal matrices \(I+e_i e_i^t\) already suffice. The equations imply \(D_iF_i=-D^tF\) for every \(i\). Summing gives \((d+1)D^tF=0\), hence \(D_iF_i=0\) for every coordinate. Each \(F_i\) is a nonzero polynomial by full support, so every \(D_i\) vanishes.

For \(d\ge2\), at least \(d+1\) fixed positive metrics are required for a uniform first-jet test covering every nonzero cubic. For a rank-one cubic \(C=\ell^3\), a nonzero \(J=\eta^4\) is invisible to the entire quartic at inverse metric \(A_i\) whenever \(\eta^t A_i\ell=0\). For fewer than \(d\) metrics such \(\eta\) exists. For exactly \(d\) metrics take a real generalized eigenvector \(\ell\) of \(A_2\) relative to \(A_1\). Two of the \(d\) vectors \(A_i\ell\) are proportional. Their span is therefore proper and again some nonzero \(\eta\) works. The upper bound \(2d-1\) is sharp for \(d=2\). This lower bound concerns detection of pointwise first jets.

## Codimension for an individual full-support cubic

If \(C\) has full support and \(J\ne0\), the linear subspace of inverse metric matrices satisfying these scalar equations has codimension at least \(d\) inside \(\operatorname{Sym}^2 E\). Write \(F_u(x)=u^tF(x)\) and \(D_u(x)=u^tD(x)\). The linear map \(u\mapsto F_u\) is injective and \(u\mapsto D_u\) is not zero by the polarization argument. Consider the rational projective map
\(
 [u]\mapsto[F_u D_u]
\)
on \(D_u\ne0\). A given nonzero homogeneous polynomial has only finitely many projective quadratic divisors, by unique factorization. Each possible divisor \([F_u]\) determines \([u]\) by injectivity. Thus the map has finite fibers on its domain. Its image spans a vector space of dimension at least \(d\). Each \(F_uD_u\) is the scalar test at \(A=uu^t\), and these rank-one symmetric matrices span \(\operatorname{Sym}^2 E\). The rank bound follows.

## Integral frames in the single-metric theorem

In the generic-coordinate result, let \(N=d\binom{d+2}{3}\) be the full first-jet dimension. The actual degree-four monomial matrix has entries cubic in the parameters of a coordinate change \(g\). For any essential \(C\), some \(N\)-row minor has determinant of degree at most \(3N\) and is not the zero polynomial. Multiplying it by the real determinant of \(g\) adds at most \(d\) to the degree. The grid \(\{0,\ldots,3N+d\}\) in every free coordinate therefore contains an invertible good frame, since a nonzero polynomial of total degree \(D\) cannot vanish on a Cartesian grid of more than \(D\) choices per coordinate. A uniform sample from a grid of size \(q\) instead has failure probability at most \((3N+d)/q\), by induction on the number of variables. For holomorphic coordinate changes take integer real and imaginary parts. The real determinant is the squared absolute value of the complex determinant. [Single-metric orbit theorem](PolarHyperplaneInduction.md)

The quartic identity used here is due to JD Jones in work on the Euclidean dual-midpoint conjecture of Frank Nielsen and Kazuki Okamura. The finite metric and codimension arguments are mathematical proofs. [Original conjecture](https://arxiv.org/abs/2609.07551)
