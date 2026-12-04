# Primitive coefficient triples admitting a collinear triple of integral inputs

Write
\[
f(X)=(aX+1)(bX+1)(cX+1)=1+AX+BX^2+CX^3
\]
with $A=a+b+c$, $B=ab+ac+bc$ and $C=abc$. Suppose three distinct positive integers $x,y,z$ admit signed integer square roots of $f$ lying on one line. Put $g=x+y+z$, $h=xy+xz+yz$ and $P=xyz$. The line's slope $m$ and intercept $n$ are rational because the abscissas and ordinates are integers. Comparing coefficients in
\[
(mX+n)^2-f(X)=-C(X-x)(X-y)(X-z)
\]
gives
\[
m^2=B+Cg,\qquad n^2=1+CP,\qquad 2mn=A-Ch.
\]
Hence $m,n$ are integers. In particular $A^2\equiv 4m^2n^2\equiv 4B\pmod C$.

To classify primitive coefficient triples we may divide all three coefficients by their gcd $d$ and multiply all inputs by $d$. The same three integer ordinates remain collinear, since scaling the abscissas multiplies the slope by $1/d$. The new slope is again integral by the displayed coefficient identity. From here assume $a,b,c$ have gcd one.

## Vieta descent

Let $k=(A^2-4B)/C\in\mathbb Z$. Then
\[
c^2-(2a+2b+kab)c+(a-b)^2=0.
\]
Its second root $c'=2a+2b+kab-c=(a-b)^2/c$ is an integer. The replacement preserves $k$ and the common gcd. When $a<b\le c$, it gives $0<c'<b\le c$, strictly decreasing the sum of the three positive entries. Reordering and iteration terminate with two equal smallest entries $(r,r,w)$. Substitution gives $w=4r+kr^2$ and therefore $r=\gcd(r,r,w)=1$. Thus $k\ge-3$ and every eligible primitive triple is generated from $(1,1,k+4)$ by Vieta replacements and reorderings. The descent imposes a necessary condition on a collinear triple. Membership alone does not ensure any positive input.

## Explicit coefficients

Define $u_0=0,\ u_1=1$ and $u_{j+2}=(k+2)u_{j+1}-u_j+2$. Extend by $u_{-j}=u_j$. These polynomial identities hold:
\[
u_{m+n}+u_{m-n}=2(u_m+u_n)+k u_m u_n,\qquad
u_{m+n}u_{m-n}=(u_m-u_n)^2.
\]
One proof uses the formal parameter $k=(z-z^{-1})^2$ and
\[
u_j=\left(\frac{z^j-z^{-j}}{z-z^{-1}}\right)^2.
\]
Both sides of each identity are polynomials in $k$, so all integral specializations, including $k=0$, follow. In particular $u_2=k+4$. Every Vieta replacement of $(u_m,u_n,u_{m+n})$ changes the corresponding index from the sum to the absolute difference of the other two or conversely. Starting at $(u_1,u_1,u_2)$, the relevant index pairs remain coprime. For $k\ge0$ the sequence is strictly increasing from $u_1$ onward, and the Euclidean algorithm on each positive coprime pair gives the reverse construction. At $k=0$ the sequence is exactly $u_j=j^2$.

The unsquared formal quotient in the formula above satisfies the integer polynomial recurrence $F_{j+2}(w)=wF_{j+1}(w)-F_j(w)$, $F_0=0,F_1=1$, with $w=z+z^{-1}$ and $w^2=k+4$. For odd $j$, $F_j$ is a polynomial in $w^2$ with integer coefficients. For even $j$, $F_j$ is $w$ times such a polynomial. Two indices among $m,n,m+n$ are odd when $\gcd(m,n)=1$. Consequently two coefficients are perfect squares and the third is $(k+4)$ times an integer square. At $k=-3,-2,-1$ the sequences are periodic with respective periods $3,4,6$. The only distinct positive primitive unordered coefficient triple across those three cases is $(1,3,4)$ at $k=-1$.

The familiar tangent at the integral point $(0,1)$ gives $x(2(0,1))=k/4$, producing a positive integral control whenever $k>0$ is divisible by four. This classification concerns a three-point line on the cubic. Six positive square inputs in the original question need not contain any such collinear triple.
