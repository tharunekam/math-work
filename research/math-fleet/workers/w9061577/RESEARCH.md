# Searching for the signed square-pyramidal representation of 8782

The target is exactly the existential proposition in **reductions/oeis-a000330.R3.H1.R2.H3.R1.lean**. Write $P(a)=a(a+1)(2a+1)/6$. Introducing the odd integer $x=2a+1$ gives $24P(a)=x^3-x$. Hence the target is equivalent to finding odd $x,y,z$ with
$$x^3-x+y^3-y+z^3-z=210768.$$

Partition pairs by $j=(x+y)/2$ and write $r=(x-y)/2$. Here $j,r$ have opposite parity. The resulting exact discriminant condition is
$$
6j r^2=210768-z^3+z-2j(j^2-1).
$$
Every candidate square with the required parity reconstructs the signed indices $((j+r-1)/2,(j-r-1)/2,(z-1)/2)$. The special fibre $j=0$ requires $z^3-z=210768$. Its sides cross between the odd integers 59 and 61, so it has no odd solution.

The congruence search will sieve the cubic modulo each nonzero pair sum, test a modular-square filter, and perform exact integer square roots only on survivors. The checker will independently evaluate the original three integer polynomials. A separate method re-expresses each pair-sum fibre as
$$Y^2=X^3-(6j)^2 X+(6j)^3(210768-2j^3+2j),\qquad X=-6jz,\quad Y=36j^2r.$$
A bounded search or a single soluble congruence is not a representation. No target proof file is staged until a triple is found. The root researcher is separately pursuing geometric and small-total-sum methods.
