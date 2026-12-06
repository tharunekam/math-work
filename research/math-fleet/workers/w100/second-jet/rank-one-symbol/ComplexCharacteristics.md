# The complex characteristic variety of the real midpoint quartic

Let \(E\) be a real Euclidean space of dimension \(n\), and write \(C(x,y)\) for the vector product of a real symmetric cubic \(C\). Put \(N=\{x:C(x,\cdot)=0\}\). All pairings below extend the Euclidean pairing **bilinearly** over \(\mathbb C\). For a first derivative \(J\) the fourth midpoint equation is
\[
 Q_C(J)(v)=2C(v,J_v(v,v))+5J_{C(v,v)}(v,v)-4J_v(v,C(v,v))=0.
\]

**Theorem.** For any real \(C\), the nonzero complex rank-one solutions \(J=\alpha\otimes D\) are precisely those with \(\alpha\in N_{\mathbb C}\) and \(D\in\operatorname{Sym}^3 N_{\mathbb C}^*\), extended by zero on \(N^\perp\). In particular a full-support real cubic has empty complex projective characteristic variety. On the manifold of cubics of each exact flattening rank \(r>0\), the quasilinear quartic system is of finite type. A smooth solution with this constant rank on a connected domain is determined by its jet of order at most
\[
 k-1,\qquad k=\binom{r+2}{3}+r(n-r),
\]
at one point, including when its active \(r\)-plane varies.

The fourth midpoint operator is from JD Jones's work. The characteristic calculation and the finite-determination theorem are W100 additions. The W403 worker independently checked the binary positivity, mixed-vector and spectral eliminations. The companion *RankOneSymbol.md* proves the real case and gives the field and ellipticity consequences used below.

## A cubic relative invariant

For \(J=\alpha\otimes D\) define \(\theta(v)=\alpha\cdot v\), \(F=C(v,v)\), \(q=\theta(F)\), \(p=D(v,v,v)\), and \(G=D(v,v)=\nabla p/3\). The divisible-polar calculation of the real paper uses polynomial identities over any characteristic-zero field. Briefly, if \(\theta\nmid q\), the original symbol on \(\ker\theta\) forces \(G=0\) there and hence \(p=\theta^2\ell\). Substitution and restriction a second time force \(\ell\) proportional to \(\theta\), after which the original equation implies \(q=0\) on that hyperplane. Thus \(q=\theta h\) for a linear form \(h(v)=H\cdot v\). Polarization gives \(C_\alpha=(\alpha H^t+H\alpha^t)/2\). The remaining identities are
\[
 2C_vG+5hG-4D_vF=0,\qquad
 dp(v)[L_yv]=\tfrac52 h(y)p(v),\quad L_y=C_y-\tfrac53 yH^t .
\]
Indeed contraction gives \(2F\cdot G=5hp\), and differentiating it and using the vector equation gives \(C_vG=5pH/6+5hG/3\).

If \(\alpha\) is proportional to a real vector, split \(D\) into real and imaginary parts and apply the real theorem. Otherwise, multiply \(\alpha\) by a complex scalar to make its real and imaginary parts orthogonal, with the first part at least as long as the second. In orthonormal real coordinates we then have \(\alpha=e_1+it e_2\), \(0<t\le1\). Let \(S\) be their real span and \(U=S^\perp\). For each real \(u\in U\), the equation \(C_u\alpha=h(u)\alpha/2\) and real self-adjointness give \(h(u)\in\mathbb R\) and \(C_u s=h(u)s/2\) as a full vector equality for every \(s\in S\). Write \(H_U\in U\) for this real component and \(b=\|H_U\|\). On \(S\) denote the four cubic coefficients by \(P=C_{111},Q=C_{112},R=C_{122},T=C_{222}\). Comparing the three binary quadratic coefficients gives
\[
 H=(P+itQ)e_1+(T-iR/t)e_2+H_U,\qquad
 P=(2+t^{-2})R,\quad T=(2+t^2)Q.
\]
In particular \(a=\alpha\cdot H=P+R+it(Q+T)\) vanishes exactly when \(Q=R=0\). In that case the binary cubic is zero, \(H=H_U\) is real, and each \(\theta_s(v)=s\cdot v\) with \(s\in S\) satisfies \(\theta_s(F)=\theta_s(v)h(v)\). Multiplication of the same reduced vector equation by \(\theta_s\) gives a rank-one solution for each real \(s\). The real theorem applied to the nonzero real or imaginary parts of \(D\) gives \(S\subset N\) and puts both parts of \(D\) entirely on \(N\).

## The eigenfactor

Suppose \(a\ne0\). The matrix \(L_\alpha=H\alpha^t/2-7\alpha H^t/6\) has rank at most two and trace \(-2a/3\). Its action by derivations on cubic polynomials has eigenvalue \(5a/2\) because \(p\ne0\). The eigenvalues of that action are sums of three matrix eigenvalues, with repetitions. If there is only one nonzero eigenvalue counted with multiplicity, it equals the trace and cannot supply that sum. A repeated pair of nonzero eigenvalues cannot supply it either. The two possibly nonzero eigenvalues therefore have the form \(a\sigma\) and \(a(-2/3-\sigma)\), with \(\sigma>0\). Indeed the resonance equation gives \((m-l)\sigma=5/2+2l/3\) for some integers \(m,l\ge0\) with \(m+l\le3\), after choosing the more frequent eigenvalue. The only possibilities are
\[
 (m,l,\sigma)=(1,0,5/2),\ (2,0,5/4),\ (3,0,5/6),\ (2,1,19/6).
\]
When \(t=1\) the covector \(\alpha\) is isotropic. The two eigenvalues are then \(a/2\) and \(-7a/6\), as is seen on \(\operatorname{span}(\alpha,H)\). This excludes \(t=1\).

Both eigenvalues are nonzero and distinct, and \(L_\alpha\) is diagonalizable because its rank is two. Let \(\ell\) be its dual linear eigenform with eigenvalue \(\lambda=a\sigma\), and also denote the representing vector by \(\ell\). Every monomial of the required weight contains \(\ell\), so \(\ell\mid p\). Each \(L_y\) preserves the line of \(p\) under derivation, hence it also preserves each irreducible factor up to proportionality. In fact writing \(p=\ell^j p_0\) with \(\ell\nmid p_0\) and reducing the differentiated identity modulo \(\ell\) after cancellation of \(\ell^{j-1}\) gives \(\ell\mid d\ell(L_yv)\). Write \(d\ell(L_yv)=d(y)\ell(v)\). Total symmetry of the original cubic gives
\[
 C_\ell=\tfrac53\ell H^t+d\ell^t
 =\tfrac53(\ell H^t+H\ell^t)+\kappa\,\ell\ell^t
\]
for a scalar \(\kappa\), since the first matrix must be symmetric. The dual eigenform lies in \(\operatorname{im} L_\alpha^t\), so \(\ell=u\alpha+wH\). Here \(w\ne0\), because \(0<t<1\) gives \(\alpha\cdot\alpha\ne0\) and the dual eigenvector equation has \(H\)-coefficient \(\lambda w=-7(\alpha\cdot\ell)/6\). The vectors \(H,\alpha\) are independent since otherwise the rank is at most one.

Subtracting \(u C_\alpha\) from the last matrix and dividing by \(w\) shows that \(C_H\) annihilates \(\ker\theta\cap\ker h\). On \(\ker\theta\) its quadratic form satisfies
\[
 C_H(n,n)=\rho h(n)^2,\qquad \rho=\tfrac{10}3+\kappa w
       =\tfrac{13}6+\frac{35a}{18\lambda}>\tfrac12 .
\]
Here \(C_H(n,n)\) denotes \(\langle C_H n,n\rangle\). The last equality uses \(\lambda=d(\alpha)=5a/3+\kappa\,\alpha\cdot\ell\) and the displayed \(H\)-coefficient of the eigenvector equation.

## Real positivity excludes the nonreal mode

Take \(n=-it e_1+e_2\), and write
\[
 c=2(Q-itR),\qquad s=h(n)=2(1+t^2)(Q-iR/t).
\]
Directly from the binary coefficients and \(C_u s'=h(u)s'/2\) on \(S\),
\[
 C(n,n)=cn+(1-t^2)H_U/2,\qquad
 h(n)(c-h(n)/2)=2(1-t^4)(Q^2+R^2/t^2).
\]
It follows that
\[
 \langle C_H n,n\rangle-s^2/2
 =(1-t^2)\bigl(2(1+t^2)(Q^2+R^2/t^2)+b^2/2\bigr)>0 .
\]
If \(b>0\), put \(e_U=H_U/b\) and \(m=-bn+s e_U\). Both covectors \(\theta,h\) annihilate \(m\), so \(C_Hm=0\). But \(C(e_U,n)=bn/2\), and pairing with \(n\) gives \(\langle C_Hm,n\rangle=-b(\langle C_Hn,n\rangle-s^2/2)\ne0\). Thus \(b=0\).

Since \(n\in\ker\theta\), the same positive real expression equals \((\rho-1/2)s^2\). Thus \(s^2\) is positive real, so \(R=0\) and \(Q\ne0\). With \(b=0\), \(L_{e_2}\) vanishes on \(U\) and its restriction to \(S\) is triangular with eigenvalues \(Q\) and \(-2T/3\). The required cubic eigenvalue is \(5T/2\). Dividing by \(Q\), the first eigenvalue becomes \(1\) and the second is negative, whereas \(5T/(2Q)>5\). No sum of three such eigenvalues can give it. This eliminates the last case. Conversely a covector in the complexified radical and a cubic supported there give zero in every term of \(Q_C\).

## Finite determination on each rank stratum

Let \(C\) have flattening rank \(r>0\). Its active plane and its essential cubic on that plane give the exact-rank manifold local analytic coordinates, of dimension \(k=\binom{r+2}{3}+r(n-r)\). Each tangent cubic vanishes on \(N^3\), by differentiating along local radical sections. The same holds after complexification. The preceding classification therefore says that the first-order symbol matrix \(A(\xi)\) on the \(k\) coordinate variations has rank \(k\) for every \(\xi\in\mathbb C^n\setminus\{0\}\).

Here is an explicit derivative bound. Put \(R_0=\mathbb C[\xi_1,\ldots,\xi_n]\) and \(M=\operatorname{coker}_{R_0} A(\xi)^t\). The dual of its homogeneous part \(M_q\) is the order-\(q\) symbol of the differentiated equations, by pairing monomials in \(\xi\) with symmetric derivative slots. Choose a constant linear map of the target of \(A\) to \(\mathbb C^{k+n-1}\). At fixed \([\xi]\) the maps losing injectivity on the \(k\)-dimensional image have codimension \(n\), while \(\mathbb P^{n-1}\) has dimension \(n-1\). Thus a generic such map gives a smaller matrix \(B(\xi)\) retaining full rank for every projective \(\xi\). Its transpose has \(k\) rows and \(k+n-1\) columns. The ideal of its maximal minors has the expected height \(n\). The Eagon–Northcott complex resolves this ideal and is minimal, because the matrix entries are linear. Its \(\binom{k+n-1}{k}\) generators of degree \(k\) are therefore linearly independent. Their number is exactly \(\dim (R_0)_k\), so the maximal minors span all degree-\(k\) polynomials. For \(n=1\) the same conclusion follows directly from the single determinant. By the adjugate identity these minors annihilate \(\operatorname{coker} B^t\), and hence its quotient \(M\). It follows that \(M_q=0\) for every \(q\ge k\).

Consequently in local real rank-stratum coordinates the differentiated equations solve uniquely for all order-\(k\) derivatives in terms of the derivatives of lower orders. Their highest-order coefficient matrix has full column rank, so a fixed nonzero minor gives a smooth local reconstruction on an open coordinate neighborhood. Along any smooth curve the derivatives through order \(k-1\) then solve a closed smooth ordinary differential equation, proving local uniqueness from those jets. Continuation along paths gives the stated determination on a connected domain. The rank-zero field is constant by definition. A change of flattening rank can change the coordinate system and the hypotheses at a boundary.

For the exactness of the maximal-minor resolution see Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Appendix A2.6, or Eisenbud and Popescu, *Syzygy Ideals for Determinantal Ideals and the Syzygetic Castelnuovo Lemma*, section 2. The assertion that the minors annihilate the cokernel also follows by multiplying each square submatrix by its adjugate. [Maximal-minor resolution](https://www.math.stonybrook.edu/~sorin/eprints/castel0608.pdf)

## Exact controls

The companion JavaScript verifier expands the binary and mixed-coordinate equations symbolically over Gaussian Laurent polynomials. The parameters \(t,Q,R,b\) and the unconstrained pure \(U\) coefficient are independent. It checks the four possible resonances and computes sample ranks over \(\mathbb F_{1009}\) directly from the original vector symbol. The ternary \(xyz\) cubic has first-symbol rank \(28/30\) and second-symbol rank \(60/60\). The ternary pure-trace example has ranks \(29/30\) and \(60/60\). An extra radical line produces ranks \(29/30\) and \(59/60\). These finite computations independently test the formulas used in the characteristic-zero argument. The new theorem has a written proof and symbolic controls. Its full Lean formalization is pending.
