# A deformation through the five-input triple (5,24,3749)

For any integer $t\ge2$ take the three positive coefficients
\[
 A=t-1,\qquad B=4t,\qquad C=t(4t+1)^2-1.
\]
Two positive inputs are $u=t+1$ and $v=4t(4t^2-1)$. At $u$ the three factors have respective roots $t$, $2t+1$, and $u+w$, where $w=4t^2+2t-1$. At $v$ their roots are $4t^2-2t-1$, $8t^2-1$, and $v+w$. In particular these two inputs work even under the stronger requirement that every individual factor be a square. They arise from the classical regular Diophantine quadruple $\{t-1,t+1,4t,4t(4t^2-1)\}$, followed by the regular extension $C=u+v+2w$ of the pair $u,v$.

At the fixed input 1 the square product condition is exactly that $4t+1$ be square, as the product is $t^2(4t+1)^3$. Equivalently $t=n(n+1)$ with an integer $n\ge1$. The three resulting inputs $1,u,v$ are distinct.

The coefficients have gcd $g=\gcd(t-1,4)$. After dividing all three by $g$, an input is multiplied by $g$. The regular positive input is
\[
 g\frac{C-A-B}{AB}=g\left(4t+6+\frac5{t-1}\right).
\]
It is an integer exactly at $t=2,3,5,6,11,21$. This follows by requiring $(t-1)/g$ to divide 5 and inspecting $g\in\{1,2,4\}$. At $t=6$ these formulas recover $1,7,31,3432$ on $(5,24,3749)$. The published fifth is 145. Its three factors are $6\cdot11^2$, $59^2$, and $6\cdot301^2$. The original five positive inputs have already been checked directly in PellSecants.lean.

## General regular D-pair construction

Let $a,u$ be different positive integers and $r$ a signed integer with $r^2=au+1$. Write
\[
 b=a+u+2r,\quad v=4r(a+r)(u+r),\quad w=2r(r+u)-1,
 \qquad c=u+v+2e w,\quad e\in\{-1,1\}.
\]
Whenever these give distinct positive coefficients, and positive distinct $u,v$, both are inputs for $(a,b,c)$. The identities $1+ab=(a+r)^2$, $1+ub=(u+r)^2$, $1+uv=w^2$, $1+av=(2r(r+a)-1)^2$, and $1+bv=(2(a+r)(u+r)+1)^2$ verify this directly. The last factors at $u,v$ are $(u+e w)^2$ and $(v+e w)^2$.

When $c>a+b$, put $g=\gcd(a,b,c)$, $L=a+r-e$. Then $L\ne0$ because $ab>0$ and $(a+r)^2=ab+1$. The regular input after primitive normalization satisfies
\[
 R=\frac{g(c-a-b)}{ab}=\frac{2g w}{L}.
\]
In fact $c-a-b=2(a+r+e)w$ and $ab=(a+r-1)(a+r+1)$. Substituting $au=r^2-1$ yields $aw=2r^3+2ar^2-2r-a$, whose value modulo $L$ is $a(2ea-3)$ after substituting $r=e-a$. Therefore an integral regular input forces $L\mid2a^2(2ea-3)$. For each fixed positive integral $a$ this is nonzero. Its positive and negative divisors enumerate every eligible $r=L-a+e$ and $u=(r^2-1)/a$ without a bound on $u$.

The exceptional positive rational weight $a=3/2$, $e=1$ instead gives $w=(2r+1)(2r^2+2r-3)/3$. For integer $r\ge2$, $r\equiv-1\pmod3$, multiplying the coefficients by two gives an integer triple with marks $u/2=(r^2-1)/3$, $v/2$, and regular mark $2(2r^2+2r-3)/3$. This separate rational scaling illustrates why the integral fixed-coefficient assumption matters.

DiophantineQuadrupleInputs.lean proves the polynomial factor identities for the adjacent family, the square product at the triangular parameter, and the denominator-cleared regular relation. The deformation recovers a known five-input example. A six-input example remains open.
