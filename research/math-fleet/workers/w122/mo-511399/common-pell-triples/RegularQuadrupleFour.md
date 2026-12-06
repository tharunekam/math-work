# Four integer inputs on the regular affine D-pair pencil

Take an integer $z\ge1$ congruent to $19$ or $-19$ modulo 81 and define
\[
 u=(8z^2-26)/27,\quad a=(3u+2)/8,\quad b=(2u+1)/3,\quad
 R=96u+8,\quad c=a+b+abR.
\]
Then $u\equiv10\pmod{24}$, the ordered positive coefficients are coprime, and four distinct positive inputs are
\[
 9,\qquad 24u,\qquad R,\qquad 24v,qquad v=4(3u+1)(12u+7)(4u+1).
\]
For example $z=19$ gives $(40,71,28922671)$, with inputs $9,2544,10184,16646440800$. For $z=62$ the coefficients are $(427,759,35409105994)$ and the inputs are $9,27312,109256,20394152369760$.

In the notation of DiophantineQuadrupleFive.md put $A=9u+6$, $r=3u+1$, $B=16u+8$, and $w=(2u+1)(12u+1)$. Then $r^2=Au+1$, $w^2=uv+1$, and $C=u+v+2w$. Dividing all three coefficients by 24 gives $a,b,c$ since the regular input becomes $R=24\cdot2w/(A+r-1)=96u+8$. The inputs $24u,24v$ follow from the original Diophantine quadruple. The regular mark follows from $1+cR=(1+aR)(1+bR)$. At 9 the identities
\[
 1+9a=z^2,qquad 1+9b=16a,qquad 1+9c=a(24u+7)^2
\]
give the integer square root $4az(24u+7)$. Also $16a-9b=1$, so the triple is primitive. The first positive parameter has $u=106$ and the displayed inputs are strictly increasing. RegularQuadrupleFour.lean gives the four product identities and the strict inequalities for every signed integer parameter $j$, where $z$ can be chosen as $|81j+19|$.

## All affine D-pair lines with a recurrent regular mark

Suppose the signed square root on an affine D-pair line is $r=pu+e$ and $A$ is a nonconstant rational affine function of $u$. From $r^2=Au+1$ one obtains $e=\pm1$, $A=p^2u+2pe$, $B=(p+1)^2u+2(p+1)e$. The cases $p=0,-1$ give a zero coefficient. For the remaining rational $p$, the two affine coefficients have nonzero determinant $-2ep(p+1)$, so their gcd is bounded whenever $u,A,B$ are integers, after clearing the fixed coefficient denominators.

Choose orientation $\sigma=\pm1$, $C=u+v+2\sigma w$, and $L=A+r-\sigma$. On an unbounded set giving an integral primitive regular input, $2w/L$ must be polynomial. Indeed its polynomial part has fixed rational denominator at integral $u$, the scaling gcd is bounded, and a nonzero remainder divided by $L$ eventually lies strictly between zero and the reciprocal of that fixed denominator in absolute value. At the root of $L$ one has $A_0=p(\sigma+e)/(p+1)$. When $\sigma=e$, this is nonzero and $A_0 w_0=A_0(2\sigma A_0-3)$, so $p=3$. When $\sigma=-e$, direct evaluation at $u=-2e/p$ gives $w_0=1+4/p$ and thus $p=-4$. The second is the first with the two source coefficients exchanged and the sign reversed. This conclusion concerns the regular input with the last coefficient $C$ as the extension, in the primitive chart of integral source coefficients.

## Complete recurrent constant classification

In the resulting raw pencils write $A=9u+6e$, $B=16u+8e$, $R_0=(12u+e)/3$, $C=A+B+ABR_0$. Fix a positive rational original input $H$. The product $F=(1+HA)(1+HB)(1+HC)$ has degree five in $u$. If its squarefree part has degree at least three, the curve obtained after removing the square polynomial factor has positive genus. Siegel's integral point theorem gives only finitely many integral $u$ at which $F$ is a rational square, since the denominator of the square root of the squarefree part is bounded after clearing its fixed rational coefficient denominators.

For a degree-one squarefree part either the two linear factors share a zero, or one of them shares a zero with $1+HC$. The former gives $u=-2e/7$ and $H=-7/(24e)$. In the latter cases use $C-A=B(1+AR_0)$ and $C-B=A(1+BR_0)$. At a zero of $A$ or $B$ this gives $H=3/(8e)$ or $-2/(3e)$ respectively. Otherwise the collision requires $R_0=H$, yielding either $9H^2+21eH+4=0$ or $12H^2+20eH+3=0$. The first has nonsquare discriminant 297. The second adds $1/6,3/2$ when $e=-1$. These exhaust all positive rational possibilities. The integer primitive odd-multiplicity factors, with their coefficients in ascending order, are

| Sign | $H$ | Squarefree part up to a constant |
|---|---:|---|
| $+1$ | $3/8$ | $26+27u$ |
| $-1$ | $2/3$ | $-247+2480u-7104u^2+6144u^3$ |
| $-1$ | $1/6$ | $8u-27u^2+24u^3$ |
| $-1$ | $3/2$ | $-128+1128u-2691u^2+1944u^3$ |
| $-1$ | $7/24$ | $-62+637u-1680u^2+1344u^3$ |

Thus $3/8$ in the positive pencil is the sole original positive constant occurring at infinitely many integral parameters. To retain it as a primitive integer mark requires a coefficient gcd divisible by 8, and the regular mark requires divisibility by 3 because $12u+1$ is coprime to 3. The gcd divides $|16A-9B|=24$. Therefore it must equal 24, giving the primitive constant 9 and precisely the $z$ progression above. This proof leaves the possibility of additional nonconstant inputs or isolated specializations.
