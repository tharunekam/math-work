# No rational cyclic 3-isogeny for any fixed-difference Jacobian

For $N=210768$, $A=6r^2-2$ and every integer $r$, the Jacobian of $2j^3+z^3+Aj-z=N$ has no rational cyclic subgroup of order three. Together with the rational-flex obstruction in UNIFORM-FLEX.md, any rational point on the plane cubic forces its Jacobian to have **positive Mordell-Weil rank**. This holds separately for all three pair differences of a potential integral solution of A000330 at 8782.

## The Jacobian

The short model is
$$E:\quad y^2=x^3+6Ax-2A^3-27N^2+4.$$
For instance PARI/GP `ellfromeqn(2*x^3+y^3+a*x-y-b)` gives the long coefficients $[0,0,-18b,6a,-2a^3-108b^2+4]$. Completing the square yields the displayed model. An independent derivation uses the slope chart based at $(0,s)$ with $s^3-s=N$. The binary quartic discriminant in the slope has coefficients $(4-3s^2,-4A,0,8-24s^2,-8A)$, invariants $I=-288A$ and $J=3456A^3+46656N^2-6912$. The short Jacobian with coefficients $(-I/3,-J/27)$ scales by $(4,8)$ to $E$.

## Division polynomial and size bound

For a short Weierstrass curve $y^2=x^3+a x+b$, the third division polynomial is $3x^4+6ax^2+12bx-a^2$. The $x$-coordinate of a nonzero point generating a rational cyclic subgroup is rational, since Galois only interchanges $P$ and $-P$. It is consequently an integer root of the monic quartic
$$f(x)=x^4+12Ax^2+(16-8A^3-108N^2)x-12A^2.$$
For $A\ge4$, both $f(x)$ and $f(-x)$ have exactly one sign change, so each has exactly one positive real root. Since
$$f(-1)=8A^3-12A^2+12A+108N^2-15>0,\qquad f(0)=-12A^2<0,$$
the negative root cannot be an integer. The two neighboring positive integers give
$$f(2A-2)=-12A^2-(216N^2-16)(A-1)<0,$$
$$f(2A-1)=24A^3-36A^2+(36-216N^2)A+108N^2-15.$$
The latter is positive for $A\ge4N+4$: $24A^3-36A^2\ge15A^3$, and $15A^2>216N^2$. The only positive real root then lies strictly between consecutive integers. Because $6\cdot401^2-2>4N+4$, only $0\le |r|\le400$ remain, including $r=0$.

## Modular certificate

Run `node research/fixed-difference/three-isogeny.mjs`. Each integer $0\le |r|\le400$ has a prime at most 41 at which the monic quartic has no root. The first obstruction-prime occurrence counts among the seven indicated primes are 5:241, 11:44, 13:91, 17:13, 19:3, 23:8 and 41:1. Primality is not needed for the implication from an integral root to a modular root.

Since $E(\mathbb Q)[3]=0$ and the hyperplane class of $C_r$ is never three times a rational point, rank zero makes $C_r(\mathbb Q)$ empty. Indeed, on a nonempty fiber choose $P\in C_r(\mathbb Q)$. If the rank is zero, the finite group $E(\mathbb Q)$ has order prime to three. Then $H-3P=3T$ for some rational $T$, so the degree-one class $P+T$ is rational and represented by its unique rational effective divisor. The degree-three linear system of $C_r$ contains the divisor $3(P+T)$, a rational flex tangent, which is impossible.
