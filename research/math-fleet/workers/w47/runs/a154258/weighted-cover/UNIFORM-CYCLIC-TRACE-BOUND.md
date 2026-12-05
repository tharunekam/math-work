# A uniform bound for two translated cyclic trace sets

Let $q\ge7$ be prime. Let $k$ be an algebraic closure of a field of odd characteristic $p\ge11$, with $p\ne q$, or a field of characteristic zero that is algebraically closed. Write $\mu_q$ for the $q$th roots of unity. Suppose $a,b,d,e$ are nonzero and $ab\ne de$. For any $c\in k$,
\[
 \#\{(x,y)\in \mu_q^2: ax+b/x+dy+e/y=c\}
 \ \le\ \left\lfloor\frac{4q+8}{3}\right\rfloor .
\]
Arbitrary translates of the cyclic subgroups are already included through the coefficients. The bound applies to the Fibonacci top-layer curves with $ab/(de)=5$ or $-5$. Those ratios differ from one in the stated characteristics.

## Reduction to traces

Equality of $ax+b/x$ at two different points implies $x_1x_2=b/a$. If $b/a\notin\mu_q$, the function is injective on the group. There is then at most one $x$ for each $y$, giving at most $q$ pairs. The same argument applies to the second coordinate.

In the remaining case the ratios $b/a$ and $e/d$ lie in $\mu_q$. Squaring permutes this odd-order group. Changing variables within $\mu_q$ gives $A(u+u^{-1})+B(v+v^{-1})=c$ with $A^2=ab$ and $B^2=de$. The second trace set, expressed in the first trace coordinate, is an affine image $s+tT$ of the first trace set $T$, where $t=-B/A$, $s=c/A$, and $t^2\ne1$.

## A polynomial for the interior traces

Put $n=(q-1)/2$ and $X=z+z^{-1}$. The symmetric Laurent polynomial
\[
 f(X)=\sum_{j=-n}^n z^j=z^{-n}(z^q-1)/(z-1)
\]
is monic of degree $n$ in $X$. Its roots are the distinct traces of the nonidentity elements, each inversion pair yielding one root. It is squarefree, and none of its roots is $2$ or $-2$. Indeed a trace of $2$ or $-2$ forces $z=1$ or $-1$, respectively. Also $f(2)=q\ne0$. The trace $2$ has multiplicity one in the list of $q$ group elements. Every other trace in this list has multiplicity two.

Write $E=z\,d/dz$. Direct comparison of Laurent coefficients gives
\[
 (z-1)(E^2-n(n+1))f+(z+1)Ef=0 .
\]
For an interior exponent $j$ the two contributions cancel as $(j-1)j-j(j-1)=0$. At either outer exponent the relevant factor is $n(n+1)-n(n+1)$. Using $E^2 f=(X^2-4)f''+Xf'$ and $(z+1)Ef/(z-1)=(X+2)f'$ gives
\[
 (4-X^2)f''-(2X+2)f'+n(n+1)f=0 .
\]
Let $g(X)=t^n f((X-s)/t)$. At their respective roots,
\[
 f''/f'=\frac{2X+2}{4-X^2}=:U,\qquad
 g''/g'=\frac{2(X-s)+2t}{4t^2-(X-s)^2}=:V.
\]

## Common roots and both boundary contributions

Let $h=\gcd(f,g)$ have degree $d_0$, and put $F=f/h$ and $G=g/h$. They are coprime, monic, squarefree and have the same degree $m=n-d_0$. A root of $h$ is disjoint from both sets of singular points because it is an interior trace in both coordinates. At such a root,
\[
 2(F'/F-G'/G)= U-V ,
\]
since the term $h''/h'$ cancels. With $L=4-X^2$ and $R=4t^2-(X-s)^2$, clear the denominators to obtain
\[
 N=2LR(F'G-FG')-FG\big((2X+2)R-(2(X-s)+2t)L\big).
\]
All roots of $h$ are roots of $N$. The leading coefficients cancel in both differences, giving $\deg N\le 2m+2$: the Wronskian has degree at most $2m-2$ when $m>0$; for $m=0$ it vanishes identically. The second parenthesis has degree at most two.

The polynomial $N$ is nonzero. The two sets $\{2,-2\}$ and $\{s+2t,s-2t\}$ differ, since equality would imply $s=0$ and $t^2=1$. At a point belonging to exactly one set, the residue of $U-V$ is one of $\pm1/2,\pm3/2$. The residues of $2(F'/F-G'/G)$ are in $\{0,2,-2\}$, since $F$ and $G$ are coprime and squarefree. These sets of residues are disjoint for $p\ge11$ and in characteristic zero. Hence the rational functions cannot be identical.

There can also be a pair between the single trace $2$ on one side and an interior trace on the other side. Let $j\in\{0,1,2\}$ count these cross-boundary values. Each supplies a further distinct root of $N$. At $X=2$ with $g(2)=0$, both $L$ and $G$ vanish. At $X=s+2t$ with $f(s+2t)=0$, both $R$ and $F$ vanish. Neither is a root of $h$, and when both cross-boundaries exist they are different. We conclude
\[
 d_0+j\le 2(n-d_0)+2,\qquad 3d_0+j\le q+1 .
\]
If the two single boundary traces match, let $v=1$; otherwise let $v=0$. We have $jv=0$. The exact hit count is $4d_0+2j+v$. For $q=3u+1$ its maximum under these integer constraints is at most $4u+4$. For $q=3u+2$ the bounds for $j=0,1,2$ are $4u+5,4u+2,4u+4$, respectively. This proves the stated uniform bound.

## Consequences for Fibonacci covering systems

In the established private-fibre argument for an inclusion-minimal full arithmetic-progression cover, choose a prime $q\ge7$ in the joint period of the normalized Fibonacci states. On the top $q$-adic layer the witnessing two-index grid contains $q^2$ points. The primes of lower valuation miss that grid. Each participating top-level prime $p$ supplies a cyclic curve of the displayed form. The ratios of the coefficient products are $\pm5$. Also $q\mid p^2-1$ for the Fibonacci state torus, excluding the exceptional characteristic five. Since $p$ and $q$ are odd, either $p-1$ or $p+1$ is a positive even multiple of $q$, so $p\ge2q-1$. The hypotheses on the field and the coefficients follow. These conclusions rely on the previously established private-grid and Binet parameterizations.

In particular, at least
\[
 M(q)=\left\lceil q^2\Big/\left\lfloor(4q+8)/3\right\rfloor\right\rceil
\]
cover primes have the top $q$-valuation. If the cover has at most $k_0$ primes then $3q^2\le k_0(4q+8)$, hence $q<4k_0/3+2$ since $\sqrt{k_0^2+6k_0}<k_0+3$. In a 35-prime cover, every such $q$ is at most 47. The minimum top-layer counts at $q=37,41,43,47,53$ are respectively $27,30,31,34,39$.

The bound is uniform in the characteristic and offset. The sharper complete exception censuses for individual small orders remain applicable. These are restrictions on full arithmetic-progression covers; the argument uses their private top layer.
