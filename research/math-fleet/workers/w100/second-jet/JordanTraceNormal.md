# The normal equations for Jordan trace cubics

Let \(A\) be a real Euclidean Jordan algebra with product \(x\circ y\) and unit \(\mathbf1\). Its full trace cubic is \(\operatorname{tr}(x^3)/3\). Its restriction to the trace-zero subspace \(A_0\) is a different cubic with a different product. We use the trace inner product \(\langle x,y\rangle=\operatorname{tr}(x\circ y)\), with \(\operatorname{tr}\mathbf1=n\), the Jordan rank. The notation \(C\), \(D\) and \(M\) refers to the coupled normal equations in [DeterminantNormal.md](DeterminantNormal.md).

**The full trace cubic has joint kernel zero in every rank. The trace-zero cubic has joint kernel zero in every rank \(n\ge4\). In rank three its joint kernel has dimension one exactly when \(\dim_{\mathbb R} A_0=2\), and otherwise has dimension zero.** In each stated nonzero-cubic case the scalar equation alone forces \(M\) to be skew. The trace-zero cubic itself vanishes for ranks one and two. For this zero tensor the two normal equations impose no constraints on the unknowns.

## Two facts about the coupled equations

Let \(F(x)=C(x,x)\), \(G(x)=D(x,x)\), \(q(x)=\langle Mx,x\rangle\). If \(F(v)=\alpha v\) with \(\alpha\ne0\), then \(C_vF(v)=\alpha^2v\), so the scalar equation reads \(5\alpha^2q(v)=4\alpha^2q(v)\). Therefore \(q(v)=0\).

Once \(M\) is skew, the vector equation contracted with \(x\) gives \(\langle F,G\rangle=0\), and differentiation gives \(C_xG+D_xF=0\). At any \(e\) with \(F(e)=e\), write \(L=C_e\). The resulting identities are
\[
(L+I)G(e)=0,\qquad (L-2I)G(e)+L(2L+3I)Me=0.
\]
If \(L\) has no eigenvalue \(-1\), \(G(e)=0\). If it also has no eigenvalue \(-3/2\), \(Me\in\ker L\).

## The full trace cubic

Here \(C(x,y)=x\circ y\). In any Jordan frame \(p_1,\ldots,p_n\), the vectors \(p_i\) and \(p_i+p_j\) for \(i\ne j\) are nonzero idempotents. The scalar equation therefore forces \(q(p_i)=q(p_i+p_j)=0\). Polarization kills every cross term of \(q\) on the span of this frame. By the spectral theorem, every \(x\in A\) has a frame expansion \(x=\sum s_i p_i\), so \(q(x)=0\) for every \(x\) and \(M^*=-M\).

For any Jordan idempotent \(p\), multiplication \(L_p\) has eigenvalues among \(0,1/2,1\). The two facts above imply \(Mp\in\ker L_p\), including \(M\mathbf1=0\) since \(L_{\mathbf1}=I\). The complementary idempotent gives
\[
-Mp=M(\mathbf 1-p)\in\ker L_{\mathbf1-p}=\ker(I-L_p).
\]
Thus \(Mp=0\). Jordan idempotents span \(A\) by the spectral theorem, hence \(M=0\). Multiplication by \(\mathbf1\) is invertible, so \(C\) has zero radical, and zero-normal elimination gives \(D=0\).

## The trace-zero cubic in rank at least four

Orthogonal projection onto \(A_0\) gives
\[
C(x,y)=x\circ y-\frac{\operatorname{tr}(x\circ y)}n\mathbf1,\qquad x,y\in A_0.
\]
Given a Jordan frame, define \(v_S=\sum_{i\in S}p_i-|S|\mathbf1/n\). Idempotence of \(\sum_{i\in S}p_i\) gives
\[
F(v_S)=(1-2|S|/n)v_S.
\]
When \(n\ge5\), this coefficient is nonzero for singletons and pairs. Hence \(q(v_i)=q(v_i+v_j)=0\), where \(v_i=p_i-\mathbf1/n\). The \(v_i\) span the trace-zero diagonal of their frame. Their diagonal and pair identities kill \(q\) on each such diagonal. The spectral theorem again gives \(M^*=-M\).

When \(n=4\), use the following orthonormal coordinates on a trace-zero diagonal:
\[
u_1=(1,1,-1,-1)/2,\quad u_2=(1,-1,1,-1)/2,\quad
u_3=(1,-1,-1,1)/2.
\]
Direct multiplication gives \(F(u_i)=0\) and \(2C(u_i,u_j)=u_k\) for distinct \(i,j,k\). Thus \(F\) on their span is the cofactor frame \((s_2s_3,s_1s_3,s_1s_2)\). The scalar frame calculation in [DeterminantNormal.md](DeterminantNormal.md) forces \(q=0\) on this diagonal. Taking spectral frames through all vectors proves skewness in rank four as well.

For \(n\ge4\) fix a primitive frame idempotent \(p_i\) and put
\[
e=\frac{p_i-\mathbf1/n}{1-2/n}=
a p_i+b(\mathbf1-p_i),\qquad a=\frac{n-1}{n-2},\quad b=-\frac1{n-2}.
\]
Then \(F(e)=e\). The operator \(C_e\) has eigenvalue \(1\) on \(\mathbb Re\), since \(e\) is an idempotent for this cubic product. On the off-diagonal Peirce spaces meeting \(p_i\), the trace term vanishes and the eigenvalue is \((a+b)/2=1/2\). On the trace-zero part of the complementary Peirce algebra \(A(p_i,0)\), the eigenvalue is \(b\). These spaces exhaust \(A_0\). None of \(1,1/2,b\) equals \(0,-1,-3/2\), so \(Me=0\). Scalar multiples of these \(e\) span the trace-zero diagonal of every frame, hence \(M=0\). Each such \(C_e\) is invertible on \(A_0\), and zero-normal elimination gives \(D=0\).

## The remaining ranks

In rank three, for trace-zero spectral coordinates \(\lambda_1+\lambda_2+\lambda_3=0\), one has
\(\sum\lambda_i^4=(\sum\lambda_i^2)^2/2\). Therefore
\[
\|F(x)\|^2=\sum_i\left(\lambda_i^2-\tfrac13\sum_j\lambda_j^2\right)^2
=\tfrac16\|x\|^4.
\]
The eikonal classification gives the asserted single planar exception, including \(D=-MC/3\) and \(M\) a multiple of an orthogonal complex structure there. [EikonalNormal.md](EikonalNormal.md)

In rank two the trace-zero coordinates are \((s,-s)\), and \(x^2=s^2\mathbf1\), so \(F(x)=0\). Rank one has \(A_0=0\). These statements follow on every spectral frame, hence on the full trace-zero space.

The Jordan spectral and Peirce facts used above are Faraut and Korányi, *Analysis on Symmetric Cones*, Theorems III.1.2 and IV.2.1. This is a pointwise mathematical proof. Lean formalization remains pending. [Trace metric and spectral theorem](https://optimization-online.org/wp-content/uploads/2024/11/jordan_and_isometric_cone_automorphisms_in_euclidean_jordan_algebras.pdf) · [Peirce decomposition](https://userpages.umbc.edu/~gowda/papers/trGOW06-01.pdf)
