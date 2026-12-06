# A quadratic gap and a second infinite four-input family

Let $b\ge1$, $c=576b^3+432b^2+105b+8$ and $F_b(x)=(bx+1)(cx+1)$. Put $q=4b+1$. Every assertion in the two gap results concerns **arbitrary rational multipliers**: $F_b(x)$ is square exactly when $(cx+1)/(bx+1)$ is a rational square.

**Linear gap.** The only positive integers $x\le24b+10$ with $F_b(x)$ square are $3,6,24b+10$. Any odd solution other than 3 exceeds $48b+15$.

Write $A=24xb^2+(9x+12)b$ and $H=2A+x+9$. Direct expansion gives
$$H^2-4F_b(x)=qx^2-(13q+1)x+(6q+3)^2-4>0.$$
Indeed, multiplying the right side by $4q$ gives $(2qx-13q-1)^2+144q^3-25q^2-6q-1$, positive for $q\ge1$. For even $x$,
$$4F_b(x)-(2A+x+8)^2=(x-6)(4b+1)(24b+10-x).$$
Between 6 and the endpoint the right side is positive and $2A+x+10>H$. The two even integers $2A+x+8,2A+x+10$ are consecutive possible even square roots of $4F_b(x)$. For odd $x$,
$$4F_b(x)-(2A+x+7)^2=(x-3)\big((4b+1)(48b+16-x)-1\big).$$
This places $4F_b(x)$ strictly between the squares of consecutive even numbers $2A+x+7$ and $H$ for $3<x\le48b+15$. The remaining small inputs 1, 2 and 4 give $F_b(x)-J^2$, respectively, equal to $30b+5,4b+1,144b^2+72b+8$, where $J=24b^2+21b+2,48b^2+30b+4,96b^2+48b+5$. In all three cases $0<F_b(x)-J^2<2J+1$. The identities for the three positive marks follow from the known B6 factorization.

**Quadratic gap.** For every $b\ge32$ the same three inputs give **all** positive solutions of $F_b(x)=Y^2$ through $16x\le(4b+1)^2$.

By the linear gap it remains to consider $6q+4\le x\le q^2/16$. Take $Y>0$ and $n=H-2Y$. The positive gap above shows $n\ge1$. Since $H\ge2q^2x$ and $q\ge129$,
$$n=\frac{H^2-4F_b(x)}{H+2Y}\le\frac{x}{2q}+\frac{(6q+3)^2}{2q^2x}<q/32+1\le q/16.$$
Here $H=((6q^2-3q-1)/2)x+6q+3$ and $(6q+3)^2/(2q^2x)\le49/(12q)<1$. Expanding the definition of $n$ gives
$$qx^2-\big(6nq^2+(13-3n)q+1-n\big)x+(6q+3-n)^2-4=0.$$
Consequently $k=6nq+13-3n-x$ is an integer satisfying
$$k=\frac{n-1}{q}+\frac{(6q+3-n)^2-4}{qx}.$$
It is positive. Since $1\le n\le q/16$ and $x\ge6q+4$, its upper bound is $1/16+(6q+2)^2/[q(6q+4)]<7$. Thus $1\le k\le6$. Substituting $x=6nq+13-3n-k$ gives
$$0=6(nk-6)q^2+(13k-3nk-k^2-6n^2+18n-36)q+(n-1)(2n+k-8).$$
For $n\ge7$, the middle coefficient is at least $-6n^2-36$, the final term is positive, and $6(nk-6)q\ge96n(n-6)>6n^2+36$. This contradicts the equation. When $n,k\le6$, the middle coefficient has absolute value at most 252 and the final term has absolute value at most 50. Since $q\ge129$, the leading term forces $nk=6$. The three pairs $(2,3),(3,2),(6,1)$ give $-12q-1,-32q,-150q+25$, respectively. The remaining pair $(1,6)$ gives $x=6q+4=24b+10$. This proves the claim.

**Another infinite family of four positive inputs.** Put $X=576b^2+240b+28$. Here
$$bX+1=(4b+1)(12b+1)^2,\qquad cX+1=9(4b+1)^3(24b+5)^2,$$
and $8X+1=2(48b+10)^2+25$. Start with $(y,z)=(15,10)$ and multiply $y+z\sqrt2$ repeatedly by $665857+470832\sqrt2$. This integral unit is congruent to 1 modulo 48 and has norm 1. Consequently $y^2-2z^2=25$, $z\equiv10\pmod{48}$ and $b=(z-10)/48$ is a positive integer after every positive iterate. The values of $b$ strictly increase. The first is 285855 and gives $y=19404495$.

Each such $b$ supplies the three known inputs $3,6,m=72b^2+54b+13$ and the further input $X$. Its square root for the full three-factor product is $3y(4b+1)^2(12b+1)(24b+5)$. They are distinct because $m>6$ and $X-m=504b^2+186b+15>0$. The first values of $b$ exceed 8 and make the three coefficients $8,b,c$ distinct. Dividing the coefficients by their gcd and multiplying all four inputs by the gcd gives primitive models. This construction proves four positive inputs for infinitely many models.

Reflecting the two roots of the displayed conic equation in $x$ and $n$ gives additional polynomial inputs for the two-factor square. The first three seeds are $x=0,3,6$. The finite polynomial orbit contains nine distinct abscissas, including $X$, $108q^3-36q^2-21q+4$ and $216q^4-72q^3-90q^2+12q+12$. A two-factor square contributes a full three-factor square whenever $8x+1$ is square.

## Every parameter at the quadratic input

The Pell construction gives the entire positive parameter set at $X$. If $s^2-2z^2=25$ with $z=48b+10$, reducing modulo 5 shows $5\mid s,z$, since 2 is a quadratic nonresidue modulo 5. Put $s=5u$ and $z=5v$, choosing $s>0$. Then $u^2-2v^2=1$ and $v\equiv2\pmod{48}$. Every positive solution is $u+v\sqrt2=(3+2\sqrt2)^n$. For a direct descent, $v$ is even and at least 2. The inverse step $(3u-4v,3v-2u)$ has a positive first coordinate smaller than $u$ and a nonnegative second coordinate. It preserves the norm and ends at $(1,0)$.

For exponents 0 through 7 the residues of $v$ modulo 48 are $0,2,12,22,24,26,36,46$. The eighth unit power is $665857+470832\sqrt2\equiv1\pmod{48}$. Thus $n\equiv1\pmod8$ and only $n=1$ gives $b=0$. Precisely the exponents $n=8k+1$, $k\ge1$, produce all positive parameters.

Writing $s_1^2=8(24b+10)+1$ for the earlier linear endpoint and $s_2^2=8X+1$ for the new quadratic input, simultaneous occurrence requires
$$8s_2^2=(s_1^2-41)^2+200.$$
The finite parameter searches test both endpoint conditions directly. This quartic reduction leaves the unrestricted simultaneous occurrence open.
