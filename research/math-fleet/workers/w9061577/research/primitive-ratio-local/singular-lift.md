# Explicit lifting at singular reductions

Here $p\in\mathcal I_N$ is prime to $AB$, so that $2,3,A,B,N$ are units. The cubic has no singular point at infinity because the partial derivatives in $X,Y$ there are $3AX^2,-3Y^2$. If a singular point exists over the algebraic closure, write it in the affine chart as $(x_0,y_0)$. Its three partial derivative equations are
$$3Ax_0^2=B,\qquad 3y_0^2=1,\qquad 2(y_0-Bx_0)=3N.$$
Eliminating the squares gives
$$36ABN x_0=4A-4B^3-27AN^2.$$
Thus both $x_0$ and $y_0=Bx_0+3N/2$ lie in the base field.

At the same $x_0$, the point $(x_0,-2y_0)$ lies on the affine cubic. Its $Y$-partial is $1-3(-2y_0)^2=-3$, which is nonzero. Consequently this explicit point lifts by Hensel. The polynomial identities producing the residue and its derivative are in `SingularReduction.lean`. This gives a second proof of the singular case of the local classification, and an explicit formula that applies uniformly at every singular prime under discussion.
