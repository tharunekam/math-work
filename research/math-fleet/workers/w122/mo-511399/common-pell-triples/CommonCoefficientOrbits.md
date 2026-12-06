# All coefficients that preserve two prescribed square factors

Fix integers $B\ge2$, $k\ge1$, and $s\ge k+2$ with $s^2-Bk^2=1$. Write
\[
 W=(B-1)k,\qquad u=(s-k)^2-1,\quad v=(s+k)^2-1.
\]
Then the nonnegative integer coefficients $c$ for which $1+uc$ and $1+vc$ are both squares are exactly one bilateral sequence. Its middle values and recurrence are
\[
 c_{-1}=1,\quad c_0=0,\quad c_1=B,\qquad
 c_{j+1}=(W^2-2)c_j-c_{j-1}+B+1.
\]
In particular, this classifies all coefficients without an upper bound. For $B=t^2+2$, $k=t$, $s=t^2+1$, $t\ge2$, the positive-index second coefficient $1+B(W^2-1)$ is the quartic in $B$ from QuarticFourInputs.md. The negative-index second coefficient is $W^2+B-1$.

## Proof

Expanding gives $u+v=2(B+1)k^2$, $v-u=4sk$, and $uv=k^2(W^2-4)$. In particular $W>2$. For signed roots $(P,Q)$ at a coefficient $c$, define
\[
 M_\pm(P,Q)=\tfrac12(WP\pm(u/k)Q,\,WQ\pm(v/k)P).
\]
These matrices are inverses. Both images are again signed roots, at respective coefficients
\[
 c_\pm=\tfrac12((W^2-2)c+B+1\pm(B-1)PQ).
\]
The formula follows by squaring either coordinate. All entries applied to a root pair are integral. Indeed $u/k$ and $v/k$ have the same parity as $W$. If $W$ is odd, $B$ is even and $k$ is odd, and $u,v$ are odd, so $P,Q$ have identical parity. In this case $PQ\equiv1+c\pmod2$, which also gives $c_\pm\in\mathbb Z$. With $W$ even, $u,v$ are even, so $P,Q$ are odd and the coefficient formula is integral again.

For $c>0$ choose both roots positive. The first coordinate $P'$ of $M_-(P,Q)$ is positive, since $Q/P<\sqrt{v/u}$ and $W>\sqrt{uv}/k$. It is also smaller than $P$. Squaring the two positive sides of $(W-2)P<(u/k)Q$ reduces this last assertion to $(W-2)P^2>us/k$. Here $P^2=1+uc>u$, and $k(W-2)-s=s^2-s-(k+1)^2>0$ by $s\ge k+2$. The new coefficient is therefore a nonnegative integer strictly smaller than $c$.

Iterating reaches $c=0$, where both roots have absolute value one. Changing both signs preserves coefficients, and changing only the sign of $Q$ conjugates $M_+$ to $M_-$. Reversing the descent thus recovers only coefficients of $M_+^j(1,1)$, $j\in\mathbb Z$. Conversely every such iterate is an integral solution. At every iterate the two neighboring coefficients sum to $(W^2-2)c+B+1$. The initial values are obtained by applying $M_\pm$ at $(1,1)$. Each ray increases strictly away from zero since $W\ge3$, $B+1>0$, and its first value is positive.

## Computational controls

The companion checker compares the recurrence with direct square testing for every admitted parameter with $s\le600$ and every $0\le c\le10000$. A separate exact signed-root calculation compares both orientations through $c\le10^{200}$ on each of the 51 quartic parameters $2\le t\le52$. The recurring two square factors do not guarantee a third square factor at an additional input.
## Arbitrary positive weights

More generally let $0<a<b$, $k>0$, $r^2-abk^2=1$, and $W=(b-a)k>2$, all integral with $r>0$. Put $u=(a+b)k^2-2rk$, $v=(a+b)k^2+2rk$. Both are positive and $uv=k^2(W^2-4)$. Enumerate the nonnegative integer seeds $c$ through
\[
 C_0=\max\!\left(0,\left\lfloor\frac{r}{k(W-2)}-\frac1u\right\rfloor\right)
\]
for which $1+uc$ and $1+vc$ are squares. For each seed choose positive roots, then take all bilateral iterates under the same matrices $M_\pm$ described above. Their union is the entire common-coefficient set. Each seed's first neighbors are
\[
 c_\pm=((W^2-2)c+a+b\pm(b-a)PQ)/2,
\]
and each ray obeys the recurrence with additive constant $a+b$. When $r\le k(W-2)$ there is only the zero seed, with neighbors $a,b$.

Indeed, the same formulas for the matrix and descent hold, with $u+v=2(a+b)k^2$ and $v-u=4rk$. If $W$ is odd, both $u,v$ are odd and $PQ\equiv1+c\pmod2$. If $W$ is even, both $u,v$ are even and $PQ$ is odd. Thus the integer-coordinate and integer-coefficient claims hold. Whenever $c>C_0$ the inequality $(W-2)(1+uc)>ur/k$ ensures strict descent. The remaining finite seeds and all their sign choices give exactly the orbits stated. A fixed pair $a,b$ has $r/k=\sqrt{ab+1/k^2}$ bounded while $W$ increases, so every sufficiently large Pell solution for that pair has just the zero seed.

For example, $(a,b,k,r)=(323,360,1,341)$ gives $(u,v)=(1,1365)$ with reduced bound eight; seeds zero and three both occur. The second seed is genuinely outside the zero orbit since the latter increases from 323 and 360 on the two rays. The accompanying source enumerates this example and compares the complete weighted method against direct testing on 4,278 sectors.
