# The pronic double cover of the square-pair ladder

In CrossQuadrupleSquarePairLadder.md put $t=n(n+1)$ and retain the original two square classes $1+(t-1)x=t y^2$, $1+Cx=t z^2$, now allowing $x\in\mathbb Q[n]$. Then $y,z$ are polynomials because the two zeros of $t$ are simple. Every polynomial solution on this larger base still belongs to the original two orbits over $\mathbb Q[t]$.

Write $D=(t-1)C$, $H=4t^2-t-1$, and $s^2=D$. The degree-eight polynomial $D(n(n+1))$ is squarefree because $D(-1/4)\ne0$ and the roots of $D(t)$ are simple. There are two rational infinities. The parent's explicit norm-one unit $\eta$ has order eight there. A smaller positive generator must divide eight, but the pole order of any nonconstant unit $P+sQ$ is $4+\deg Q$. Order four would require constant nonzero $Q$ and $P=\pm QH$, whose norm is $4Q^2t$, nonconstant. This proves the unit group remains $\{\pm\eta^j\}$.

For $f=Cy+sz$, its norm is $8Ct(2t+1)$ of degree ten. The pole orders at infinity sum to ten. Multiplication by $\eta^j$ and conjugation allow the larger order to be $m\in\{5,6,7,8,9\}$. Consequently $\deg y\le m-6$, $\deg z\le m-4$. Order five is impossible because $y=0$ would imply $-(t-1)z^2=8t(2t+1)$, impossible for real $n$ sufficiently large.

At $n=0,-1$, the two sign choices require $z=\pm y$ independently. At the irreducible quadratic $2n^2+2n+1$, one further rational sign requires $z\equiv\pm y$. Each follows by evaluating the norm identity at a simple norm zero, where the two square-root values are nonzero. At the opposite infinity the pole order is at most $10-m$. Since $s=H-2t/H+O(n^{-8})$ at the other branch choice and $\deg z\le5$, the resulting constraint is
\[
 \deg[H C y-(H^2-2t)z]\le14-m.
\]
All constraints are homogeneous rational linear equations. The 32 choices of $m$ and the three signs have only two nonzero kernels. In order six there is $y=1,z=4t+1$. In order eight there is $y=1-2t,z=-(8t^2+2t+1)$. In each case the kernel has dimension one and the prescribed norm fixes the remaining scale up to sign. Opposite conjugation restores both signs of $z$. Thus the cover introduces no additional polynomial orbit. The previously established per-word finiteness on the integral $t$-line applies to its pronic subset.

The companion verifier performs fraction-free elimination for every system, including both independent signs at the two roots of $t$. Its result includes every zero-dimensional system as well as both one-dimensional kernels.
