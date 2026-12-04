# Independent check of the collinear-input classification

The source reviewed is paired-lines/classification.md, SHA-256 cb70e37c4e130c8f1cb7a8dc9cdb3871cb19d34a0aca148866d98e754b3605fc. Its parametrization is a necessary condition for three distinct positive integral inputs with collinear signed ordinates. An arbitrary six-input solution need not contain three collinear points.

Write $A=a+b+c$, $B=ab+bc+ca$, $C=abc$. Comparing the square of the rational line $mX+n$ with the cubic gives $m^2=B+C(x+y+z)$ and $n^2=1+Cxyz$. A reduced rational with integral square is an integer. The middle coefficient $2mn=A-C(xy+yz+zx)$ now gives $A^2\equiv4B\pmod C$. Dividing the coefficients by their common gcd and multiplying all inputs by it preserves collinearity. The square-coefficient conclusion concerns the primitive triple.

Let $k=(A^2-4B)/C$. The quadratic in $c$ gives a second integral root $c'=(a-b)^2/c=2a+2b+kab-c$. This replacement preserves the common gcd. For $a<b\le c$, it gives $0<c'<b$, so descent ends with $(r,r,w)$, where $w=r(4+kr)$. Primitivity gives $r=1$, hence $k\ge-3$. In fact the three coefficients are pairwise coprime, since any prime dividing two divides the third by the same quadratic identity.

For the parametrization put $F_0=0,F_1=1,F_{i+2}=wF_{i+1}-F_i$. Formally set $w=z+z^{-1}$ and $u_i=F_i^2$, with $k=w^2-4$. Multiplication of Laurent polynomials proves the two trace identities before any specialization, including $k=0$. Each Vieta neighbor of $(u_m,u_n,u_{m+n})$ is again of this form, using the sum or absolute difference of the other two indices. Their gcd remains one. Conversely the subtractive Euclidean algorithm takes each positive coprime pair to $(1,1)$ and reverses to give its parametrized triple for $k\ge0$. For odd $i$, $F_i$ belongs to $\mathbb Z[w^2]$, and for even $i$ it belongs to $w\mathbb Z[w^2]$. Exactly two of $m,n,m+n$ are odd. Thus two primitive coefficients are squares and the remaining one is $(k+4)$ times a square. At $k=0$ all are squares. For $k=-3,-2,-1$ the recurrence has periods 3, 4, 6 respectively. The only distinct positive coefficient triple among those orbits is $(1,3,4)$.

## The exceptional triple has no positive square input

Suppose $(x+1)(3x+1)(4x+1)$ is square. We have $\gcd(4x+1,3x+1)=1$ because $4(3x+1)-3(4x+1)=1$, and $\gcd(4x+1,x+1)$ divides 3. The squarefree part of $4x+1$ must divide 3. Since $4x+1$ is 1 modulo 4 while three times an odd square is 3 modulo 4, we obtain $4x+1=r^2$ with $r$ odd. Reducing modulo 8 gives $x$ even.

Now $\gcd(x+1,3x+1)$ divides 2 and both factors are odd. Since their product is square, $x+1=p^2$. Then $(2p-r)(2p+r)=4p^2-r^2=3$. Its positive factors must be 1 and 3, which gives $p=r=1$ and $x=0$. This excludes every positive input. A search for actual positive collinear triples may therefore omit all negative $k$.
