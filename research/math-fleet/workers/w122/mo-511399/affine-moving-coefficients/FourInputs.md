# Four positive inputs on a negative-Pell family

Take $t,s>0$ with $s^2=10t^2+14t+5$, and set

$$
b=18t+11,\qquad c=1+(t+1)b.
$$

Then the triple $(1,b,c)$ has at least four distinct positive integer inputs giving a square product, in the order

$$
 t,\qquad 14t+9-4s,\qquad 9t+4,\qquad 14t+9+4s.
$$

The first two values of $t$ in the recurrence below are 11 and 16,871. At $t=11$ the coefficients are $(1,209,2509)$ and the four inputs are $11,15,103,311$. This individual example also occurs in the earlier finite census. The formulas give an infinite family. The previous affine classification gives the inputs $t,9t+4$ for arbitrary $t$.

Put $U=28t+18$, $V=36t^2+28t+1$ and

$$
 2L(x)=(-198t^2-283t-101)x+(324t^3+504t^2+205t+9).
$$

The identity

$$
4(1+x)(1+bx)(1+cx)-(2L(x))^2
=(x^2-Ux+V)(18t+11)
(-162t^3+72t^2x-279t^2+116tx-128t+48x-7)
$$

shows that the two roots of the quadratic give squares. Its discriminant is $64(10t^2+14t+5)$. At either signed $s$, the ordinate is the integer

$$
-2(198st^2+283st+101s+612t^3+1310t^2+939t+225).
$$

The inequalities $13t+9>4s>5t+5$ follow by squaring and using the equation for $s^2$, giving the stated strict order. The negative-Pell equation $(10t+7)^2-10s^2=-1$ has the solution $(10t+7,s)=(117,37)$. Multiplication by $721+228\sqrt {10}$ preserves the norm and the residue of $10t+7$ modulo 10, and strictly increases both positive coordinates. This proves infinitude.

The file PellConjugates.lean kernel-checks the square identity, a signed integer witness for each conjugate, and the norm-preserving recurrence in Lean 4.33.1. The program pell18.py independently verifies the four roots by integer arithmetic.

## Comparison with Sadowski's conjugates

The calculation also recovers Christopher Sadowski's previously known conjugates on the $(k,l)=(12,7)$ family, reported by Andrej Dujella. [MathOverflow 511399](https://mathoverflow.net/questions/511399)

For each of 81 affine families we took the nine signed chords or tangents from the three abscissas $0,t,mt+n$. For the rational third intersection $Q$, replacing the original line slope $M_0$ by $M$ changes the sum of the two remaining abscissas by $(M^2-M_0^2)/(bc)$. The program conjugates.py uses polynomial CRT to find slopes for which this change is affine and both symmetric polynomials of the pair have degrees at most one and two. The sweep tested 2,176 lines and recovered a positive nonsplit quadratic pair for exactly the two isolated $(k,l)$ families. Direct multiplication verifies each recorded line identity.

Over the new conic write $t=-1+(2z+6)/(10-z^2)$ and $s=1+z(t+1)$. Exact rational group arithmetic tested 116 combinations of the points with abscissas $0,9t+4,14t+9+4s$ and rational two-torsion, using coefficients of absolute value at most 2 and total absolute value at most 3. Checking poles in the $z$-line left precisely the four positive formulas and the abscissas $0,-1$ among these combinations. This bound concerns that finite group calculation.

The first eight positive parameters in the displayed recurrence were separately checked using all signed coefficient combinations of these three points with each coefficient of absolute value at most 4, followed by every two-torsion translation. Each specialization gave the four listed inputs in this group box. Every resulting integer abscissa was verified by computing the exact square of its ordinate.

In a separate finite search, positive $t\le1024$ and $s\le24$ in the infinite affine row of the earlier classification, together with the isolated $(18,11)$ row, gave 49,152 models. Here $s$ indexes an affine family and is independent of the Pell coordinate above. At each specialization, the two guaranteed marks were supplemented by every positive input through 32,768. Forty-one models had a third mark. All 41 then received complete squarefree-class and Pell scans through $10^{500}$. The counts were 37 models with three inputs, three with four, and one with five. The five-mark model $(1,24,97)$ had already been classified over all heights. The Pell program and its class enumeration are shared with the two-common-square-heights packet.
