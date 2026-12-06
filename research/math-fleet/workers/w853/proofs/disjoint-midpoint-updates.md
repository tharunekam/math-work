# Superposing disjoint midpoint modifications of the path distance permanent

For \(D_{ij}=|i-j|\), let \(L\) on consecutive sites \(a,b=a+1,c=a+2\) add 1 to both orientations of \(ab,bc\) and subtract 2 from both orientations of \(ac\). Suppose pairwise vertex-disjoint consecutive triples have already been modified by individual strengths \(t\in[0,1/2]\), giving a matrix \(A\). On any further disjoint triple and for \(0\le s\le1/2\),
\[
                \operatorname{per}(A+sL)\ge\operatorname{per}(A).
\]
There is strict inequality for \(s>0\) and \(n\ne4\). The full nearest two band exchange also involves overlapping triples and two endpoint edges.

## Exterior elimination

Let \(E\) be the complement of the fresh triple, \(B=A_{EE}\), \(X=\operatorname{diag}(x_e:e\in E)\), \(Z=\det(I-XB)^{-1}\), \(Y=(I-XB)^{-1}X\). Work in the squarefree quotient \(x_e^2=0\), writing \(x_E=\prod_{e\in E}x_e\). The matrix \(Y=X+XBX+\cdots\) is symmetric. Let \(J=\{a,b,c\}\) and \(K=A_{JJ}+A_{JE}Y A_{EJ}\). Splitting a matching into cycles on \(E\) and paths joining the three local rows and columns gives
\[
       \operatorname{per}(A+sL)=[x_E]Z\operatorname{per}(K+sL).
\]
The exterior incidence rows of the fresh triangle are \(w+v,w,w-v\) with \(w_e=|e-b|\) and \(v_e=\operatorname{sgn}(e-b)\). Put \(m=w^TYw,\ q=v^TYv,\ l=w^TYv\). Then \(K_{aa}=m+q+2l,\ K_{cc}=m+q-2l,\ K_{ac}=2+m-q,\ K_{bb}=m,\ K_{ab}=1+m+l,\ K_{bc}=1+m-l\). Expanding the three-by-three permanent yields
\[
       \operatorname{per}(K+sL)-\operatorname{per}(K)
                 =4s(1+mq-l^2-s(1+s)).
\]
In particular both quadratic and cubic coefficients are \(-4\). Put \(S=wv^T-vw^T\). The two-column determinant lemma gives \(\det(I-YS)=1+mq-l^2=ZH_+\) for \(H_+=\det(I-X(B+S))\).

## Squarefree positivity

Within each side of \(b\), the nonzero entries of \(D_E+S\) run from larger to smaller indices. The cross entries run from left to right. Order the left side first in decreasing order, then the right side in decreasing order. The matrix is triangular. Each old triangle occupies three consecutive positions and modifies only its own diagonal block. Thus \(H_+\) factors over old triples. The factor on sites \(x,y,z\) in spatial order at strength \(t\) is
\[
 H_t=1-t(2+t)(xy+yz)+2t(4-2t)xz+(8t+4t^2+4t^3)xyz .
\]
Indeed the oriented nearest entries are \(2+t,t\) and the oriented second-nearest entries are \(4-2t,-2t\).

In the squarefree quotient \(Z\) is the product of \(1+\operatorname{wt}_B(\gamma)x_\gamma\) over directed simple cycles, counting each cyclic order once. This is the disjoint-cycle expansion of the squarefree coefficients of the reciprocal determinant. All its factors are nonnegative. Reserve the two distinct nearest two-cycle factors \((1+(1+t)^2xy)(1+(1+t)^2yz)\) on each old triple. Multiplying these by \(H_t\) gives exactly
\[
       1+xy+yz+2t(4-2t)xz+(8t+4t^2+4t^3)xyz
\]
in the quotient. Hence \(ZH_+\) is coefficientwise nonnegative with constant 1. The exact gain satisfies
\[
 4s[x_E]Z\{ZH_+-s(1+s)\}
          \ \ge\ 4s(1-s(1+s))\operatorname{per}(B).
\]
All off-diagonal entries of \(B\) are positive. Its permanent is positive if \(|E|=0\) or \(|E|\ge2\). For \(|E|=1\) both \(Z\) and \(ZH_+\) lack a linear term, so the gain is zero.
