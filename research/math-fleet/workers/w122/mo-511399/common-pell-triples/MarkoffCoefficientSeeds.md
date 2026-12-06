# Reduced positive coefficients on an integral Markoff surface

The four-square coefficient problem from CommonCoefficientOrbits.md admits a constructive parametrization of all its possible reduced seeds. Let $a,b,k,r$ be positive integers, $a<b$, $r^2-abk^2=1$, and $W=(b-a)k>2$. Set $h=r-ak$. Then
\[
 q=W-2h=\frac{h^2-1}{ak},\qquad
 a=\frac{h^2-1}{kq},\quad b=a+W/k,\quad r=ak+h.
\]
Here $h\ge2$ and $q\ge1$ since $r>ak$ and $h=1$ forces $W=2$. Conversely every $h,q,k>0$ with $h\ge2$, $kq\mid h^2-1$, and $k\mid 2h+q$ gives a sector by these formulas. Its marked heights are
\[
 u=kq,\qquad v=k(W^2-4)/q.
\]
Replacing $k$ by one multiplies each admissible coefficient by $k$ and divides both heights by $k$. Thus every primitive triple and both of its prescribed marks are represented at $k=1$. For a specific positive $k$, keep just the coefficients of the $k=1$ chart divisible by $k$ and divide them by $k$.

At $k=1$, let $c>0$ be a reduced seed and choose positive $P,Q$ with $P^2=1+qc$, $Q^2=1+(W^2-4)c/q$. Put $X=2P$, $Z=PW-qQ$. The equalities above are equivalent to
\[
 X^2+Z^2+W^2-XZW=4+q^2.
\]
Moreover $Z>0$, since $P^2W^2-q^2Q^2=X^2+W^2-(4+q^2)>0$. Substitution in the descent bound gives the exact reduced condition
\[
 (X^2-4)(W-2)\le(W-2)^2-q^2.
\]
In particular $X^2<W+2$. The smaller root in $Z$ is less than $W$, because the monic quadratic at $Z=W$ is $X^2-(4+q^2)-(X-2)W^2<0$. Hence $W$ is the largest coordinate. Conversely take a positive integral point on this surface with largest coordinate $W$, an even coordinate $X\ge4$, and the other coordinate $Z$. Require $h=(W-q)/2\ge2$ integral, $q\mid h^2-1$, $q\mid (X/2)^2-1$, $q\mid(XW/2-Z)$, and the reduced inequality. Then $c=((X/2)^2-1)/q$ is precisely such a positive seed, by the displayed equation. Sign choices of $Q$ leave $c$ unchanged.

## Complete positive enumeration

Write a positive solution in increasing order $i\le j\le w$, with $K=4+q^2$. If $i\ge3$, the quadratic at $j$ is $i^2-K-(i-2)j^2<0$. Consequently $w>j$, whereas its integer companion $w'=ij-w$ is less than $j$. Positive descent stops at a coordinate at most two or a nonpositive companion. If $w'=2$, then $(j-i)^2=q^2$. All such first interior vertices are $(m,m+q,m(m+q)-2)$ for $m\ge3$. If $w'\le1$, then $i^2+j^2-ij\le K$ (for $w'=1$ use $w=ij-1$, and for $w'\le0$ use $i^2+j^2\le K$). This bounds $j$ by $2\sqrt{K/3}<2q+6$. Test these finitely many pairs directly for the companion condition. Boundary points with a coordinate one obey the same finite bound. Those with a coordinate two have the form $(2,m,m+q)$. A positive reduced seed here must satisfy $m^2<m+q+2$, so only $m\le2q+6$ needs inspection.

From each interior starting vertex, reflect either smaller coordinate using $i\mapsto jw-i$, applying only one reflection when the two smaller coordinates agree. Each move strictly increases the largest coordinate. The preceding descent proves that this reaches all positive candidates. Odd $q$ makes $m(m+q)-2$ even, whereas admissible $W$ has the same parity as $q$. Such a starting vertex can be skipped as soon as even its smaller child exceeds the cutoff. Each of the congruences and the exact reduced inequality is applied to both smaller coordinates.

For example $q=1$, even $m\ge4$, and $W=m^3+m^2-3m-1$ give an infinite family of two different coefficient orbits. The point $(m,m(m+1)-2,W)$ is obtained by two reflections from $(2,m,m+1)$. Its reduced positive seed is $m^2/4-1$. The other seed is zero. The first positive neighbors of zero have coefficients $(h^2-1)$ and $(h+1)^2-1$, both exceeding this positive seed. For $m=4$, this gives $W=67$ and the seed three.

## Finite positive search

An independent direct seed enumeration agreed on all 412 populated sectors with $h\le12000$, $q\le48$, $k=1$. With $q=1$ and $W\le10^{15}$ the tree visited 318,270 interior triples and returned 102,866 different sectors with a positive seed. With $1\le q\le64$ and $W\le10^{10}$ it visited 3,649,904 interior triples and returned 194,249 distinct sectors with a positive seed. Every populated sector in both ranges had exactly one positive reduced seed in addition to zero.

The first positive coefficient on either side of each seed, together with the positive seed itself, produced 1,942,490 primitive triple occurrences in the second range. Their exact coefficient triples are pairwise distinct. The duplicate check used a preliminary bit filter, then reexamined every candidate with the complete three integers in a second pass.

Taking two iterates in each direction instead gave 16,316,916 triple occurrences. For ordered source coefficients $A<B<C$ there is a new positive integral regular input on the primitive chart exactly when $C>A+B$, $A\mid C-B$, $B\mid C-A$, and the resulting input differs from the two prescribed ones. Indeed the divisibilities force $\gcd(A,B)\mid C$ and give $\operatorname{lcm}(A,B)\mid C-A-B$. Exactly 62 different primitive triples passed. On every such curve, all inputs $1\le x\le2^{24}$ were tested with 32 necessary modular square conditions and an exact integer square root on survivors. There were 1,040,187,392 positions and 171 survivors including positive controls.

A separate complete projection covered every positive $x\le10^{400}$ on all 62 curves. The squarefree part of $1+cx$ must divide the product of the distinct primes of $(c-a)(c-b)$; the bounded Pell projection from switched-full-kernel.mjs enumerates the first two factors for each surviving class. The present replay factors the two coefficient gaps exactly even when they exceed the binary floating-point integer range. There were 308,992 classes, 19,178 after local tests, and 34,039 candidate positions. Sixty models had exactly their three original marks through this bound. The other two are $(1,2,187)$ at $2,24,92,28560$ and $(2,3,1199)$ at $1,40,199,3960$. These two agree with the separate $10^{1200}$ projection in SignedAndMixedCoefficientSearch.md. Neither the finite tree census nor these bounded input projections infer a global upper bound of five inputs for arbitrary coefficient triples.
