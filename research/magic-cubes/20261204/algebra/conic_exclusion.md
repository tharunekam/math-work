# No rational conic through a positive distinct additive cube grid

Consider the projective variety over the rationals of matrices of roots satisfying
\[
 L_{ij}^3+L_{k\ell}^3=L_{i\ell}^3+L_{kj}^3.
\]
It has no nonconstant rational parametrization by nine homogeneous forms of a common degree at most two that has a specialization at nine distinct positive roots. Here “nonconstant” means up to common projective rescaling. A rational root matrix at a single point remains possible.

## Honest rectangles

Use one 2 by 2 rectangle. A relation of four cubes of linear binary forms cannot involve four different directions, by the Vandermonde determinant. When forms in a direction are grouped, a cancellation among a pair of terms forces equal roots at a positive specialization. A single direction throughout the rectangle forces proportionality. Applying this to overlapping rectangles disposes of degree one.

For degree two, if any two of the four forms in a rectangle are proportional, group them. If they cancel, positivity and distinctness are violated, or an equal pair on opposite sides remains. If they do not cancel, the three terms give a map from the parameter line to a smooth plane cubic, possibly after choosing constant complex cube roots for the coefficients. Riemann–Hurwitz implies that the map is constant. All four forms are proportional. A neighboring rectangle sharing an edge then has a proportional pair, so all forms in the grid are proportional. Hence every rectangle of a nonconstant grid is an honest two-cube identity (four pairwise nonproportional binary quadratics).

## The three partitions of one rectangle

Write one such identity as \(f_1^3+f_2^3=f_3^3+f_4^3\). Each of the three pair partitions of the signed terms defines a sextic expressed as the sum of two cubes of quadratics in at least two ways. In the grid, a third row or a third column gives a third representation of each of the two axis differences. Reusing an unordered representation would either repeat its entries or replace the ordered roots \((a,b)\) for a difference by \((-b,-a)\), contradicting positivity. Thus two of the three sextics must admit at least three representations.

Reznick’s Theorems 1.1 and 4.3 identify any honest seed up to a complex linear change of the two binary variables, permutation, signs, and cube roots of unity with his family \(F_{2,\lambda}\). Its type \(T=\lambda^2\) is rational and positive when the seed consists of rational forms (Theorem 4.4 and its preceding discussion). This can also be seen by taking the plane of the irreducible conic on the Fermat surface. Its residual line is rational, hence one of the three rational pair-cancellation lines. The plane has a rational equation \(f_1+f_2=T(f_3+f_4)\) after a suitable signed permutation. Cancelling the sums in the cube equation gives \(f_1^2-f_1 f_2+f_2^2=T^{-1}(f_3^2-f_3 f_4+f_4^2)\), proving positivity. Take real \(\lambda\), with \(\lambda\ne0,\pm1\).

In the notation of (1.10)–(1.13), \(p_1,p_2\) are both similar to \(B_{\lambda^3+\lambda^{-3}}\), which has exactly three representations by Reznick’s Theorem 5.5. Its parameter is real of absolute value greater than 2. The partner \(p_3\) is similar to \(A_{4\lambda^6-1}\), which has exactly two representations by Theorem 5.4. The special parameters \(-5,-1,3\) are unavailable, and 0 or 15 would require \(T^3=1/4\) or 4, impossible for rational \(T\). Therefore the axes must be \(p_1,p_2\).

## Four closing conditions

Put \(u=\lambda^3\). Change binary variables as in Reznick’s real chart on page 4 and set \(t=y/x\). The forms are
\[
\begin{aligned}
F_1&=(1-2u)+3(1+2u)t^2,\\
F_2&=\lambda[(2-u)-3(2+u)t^2],\\
F_3&=(1+u)+6ut+3(1-u)t^2,\\
F_4&=\lambda[-(1+u)-6t+3(1-u)t^2],\\
F_5&=F_3(-t),\qquad F_6=F_4(-t),\\
F_7&=-[2(2u+u^3)(1-3t^2)+(1+5u^2)(1+3t^2)]/(1-u^2),\\
F_8&=\lambda[2(1+2u^2)(1-3t^2)+(5u+u^3)(1+3t^2)]/(1-u^2).
\end{aligned}
\]
The two triples are
\[
 F_3^3+F_4^3=F_5^3+F_6^3=F_1^3+F_2^3,\quad
 F_4^3-F_5^3=F_6^3-F_3^3=F_7^3+F_8^3.
\]
Starting with the signed seed rows \((-F_4,-F_5)\) and \((F_3,F_6)\) loses only swapping axes, the two chosen levels, and simultaneous overall sign. Hence the third column uses \((-F_i,F_{3-i})\) with \(i=1,2\), and the third row starts \((-F_j,F_{15-j})\) with \(j=7,8\). All cube-root-of-unity ambiguities disappear on cubing. The missing corner must satisfy
\[
 Z^3=R_{ij}=F_4^3-F_i^3-F_j^3 .
\]
The explicit chart is available for real \(\lambda\) even if the linear variable change from the original rational forms is complex, which suffices to exclude existence of a complex quadratic \(Z\).

## A short coefficient obstruction

Write \(F_4=\lambda(a+bt+ct^2)\), with \(a=-(1+u)\), \(b=-6\), \(c=3(1-u)\). Set \(q=Z/\lambda\). The subtracted forms are even. Comparing the coefficients of \(t,t^5\) in \(q^3\) and \((a+bt+ct^2)^3\) yields
\[
 q=ra+(b/r^2)t+\epsilon rct^2,\qquad \epsilon=\pm1 .
\]
Comparing the coefficient of \(t^3\) gives
\[
 r^{-6}=1+6(1-\epsilon)ac/b^2=
 \begin{cases}1,&\epsilon=1,\\u^2,&\epsilon=-1.\end{cases}
\]
These identities are valid over the complex numbers. The constant and leading coefficients of each \(R_{ij}\) can be checked from the displayed forms. Set
\[
 P_A=u^6+69u^4+129u^2+17,\qquad P_B=17u^6+129u^4+69u^2+1.
\]
The columns in the table below give the constant and leading coefficients of \((1-u^2)^3R_{ij}\) after separately removing the factors \((u+1)^3\) and \(27(u-1)^3\), respectively.

| \((i,j)\) | Constant after removal | Leading after removal |
|---|---:|---:|
| \((1,7)\) | \(uP_A\) | \(uP_A\) |
| \((2,8)\) | \(-uP_A\) | \(-uP_A\) |
| \((1,8)\) | \(-P_B\) | \(P_B\) |
| \((2,7)\) | \(P_B\) | \(-P_B\) |

As \(c/a=3(u-1)/(u+1)\), this forces \(\epsilon=1\) in the first two cases and \(\epsilon=-1\) in the other two. The constant coefficient gives \(|r^3|=P_A/|1-u^2|^3\) in the former cases and \(|r^3|=P_B/(|u|\,|1-u^2|^3)\) in the latter. Both \(P_A\) and \(P_B\) are strictly greater than \(|1-u^2|^3\) for \(u\ne0\) (they also exceed \((1+u^2)^3\)). This contradicts the coefficient of \(t^3\) in every case.

Source: [B. Reznick, *Equal sums of two cubes of quadratic forms*](https://arxiv.org/pdf/2002.00888). Exact symbolic verification is in `reznick_grid.py`.
