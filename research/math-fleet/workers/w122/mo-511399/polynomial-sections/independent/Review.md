# Polynomial square classification

Let $t\in\mathbb Q[x]$, $A=1+xt$, $B=1+x(t-1)^2$, and $q=x^2+3x+1$. The polynomial $(1+x)AB$ is a square in $\mathbb Q[x]$ precisely for $t=0,1,x+3,4x+4$.

For constant $t\ne 0,1$, the product has degree three. For nonconstant $t$ of degree $d$, its degree is $3d+3$, so $d$ must be odd. The identity $xB-(xt-1-2x)A=q$ implies every common irreducible factor of $A,B$ divides $q$. This quadratic is irreducible over $\mathbb Q$, with discriminant $5$, and $q(-1)=-1$. The squarefree part of $A$ can therefore contain only $x+1$ and $q$. Its even degree excludes $x+1$. Comparing all irreducible-factor multiplicities and the constant terms gives

$$ A=h u^2,\qquad B=(x+1)h v^2,\qquad h\in\{1,q\},\qquad u,v\in\mathbb Q[x]. $$

All the explicit factors have value one at zero, so each remaining nonzero scalar is a rational square.

Set $x=-s^2$, $F=s(t(-s^2)-1)$, $G=v(-s^2)$. Let $H=s$ for $h=1$, and $H=s(2-s^2)$ for $h=q$. In both cases $F^2-(H^2-1)G^2=1$. Write $r=\deg H$. For nonzero $G$, $k=\deg F=r+\deg G$, and one may choose the sign of $G$ so $F+HG$ has degree $k$. The identity $(F-HG)(F+HG)=1-G^2$ gives $G=\pm1,F=\pm H$ when $G$ is nonzero constant. For nonconstant $G$, it gives $\deg(F-HG)=k-2r$. Multiplication by the inverse of $H+\sqrt{H^2-1}$ carries $(F,G)$ to $(HF-(H^2-1)G,HG-F)$, another solution, now of first-coordinate degree $k-r$. The degree falls until a constant solution or the degree-$r$ case. Reversing the steps shows that $F=\pm T_m(H)$, where $T_m$ is the Chebyshev polynomial of the first kind. Changing the sign of $G$ amounts to inversion and preserves the first coordinate. Since $F,H$ are odd and $F$ is nonconstant, $m$ is odd.

At $s=1$, $H=1$, $F(1)=\pm1$, and $A(-1)=-F(1)=h(-1)u(-1)^2$. Hence $F=-T_m(H)$ for $h=1$ and $F=T_m(H)$ for $h=q$. Also $A(-s^2)=1-s^2-sF(s)$.

For $h=1,m\ge5$, take $s=\cos(\pi/m)\ge1/\sqrt{2}$. Then $F(s)=1$ and $A(-s^2)\le 1/2-1/\sqrt{2}<0$, contradicting $A=u^2$. For $h=q,m\ge3$, continuity gives $1<s<\sqrt2$ with $H(s)=\cos(\pi/m)$, since $H(1)=1$ and $H(\sqrt2)=0$. Here $F(s)=-1$ and $A(-s^2)=(2-s^2)+(s-1)>0$. But $q(-s^2)=(s^2-1)(s^2-2)-1<0$, a contradiction.

The surviving indices $m=1,3$ for $h=1$ give $t=0,4x+4$, and $m=1$ for $h=q$ gives $t=x+3$. Including the constant case $t=1$, explicit square roots are $x+1$ for $t=0,1$, $(x+1)q$ for $t=x+3$, and $(x+1)(2x+1)(4x+1)$ for $t=4x+4$.

Independent finite arithmetic checked all 83,521 polynomials of degree at most three with each coefficient in $\{-4,-7/2,\ldots,7/2,4\}$. The exact coefficient recursion for a square root returned precisely the four listed polynomials.
