# The common part of the difference and sum blocks

Write $P(z)=\prod_{i=1}^k(z+i)$ and $M(z,k)=\operatorname{lcm}_{1\le i\le k}(z+i)$. Let $n\ge0$, $k\ge2$ and $m\ge n+k$. Define the positive quantities
\[
\Delta=m-n,\qquad H=m+n+k+1,\qquad D_s=\Delta+s,\quad H_t=H+t\quad(|s|,|t|<k).
\]
Put $L_D=\operatorname{lcm}_sD_s$, $L_H=\operatorname{lcm}_t H_t$, $G=\gcd(L_D,L_H)$ and $M_0=\gcd(M(n,k),M(m,k))$. Each full prime power in $M_0$ has an owner $A_i=n+i$ in the earlier block and $B_j=m+j$ in the later block. It divides both $B_j-A_i=D_{j-i}$ and $B_j+A_i=H_{i+j-k-1}$. Consequently $M_0\mid G$.

Let $b/a=P(m)/P(n)>1$ in lowest terms. This ratio determines a finite integer $C$ and a finite set of integers $X$, defined below solely in terms of $a,b,k$, such that at every height
\[
 G\mid\operatorname{lcm}\big(2M_0,C,\{2n+k+1-x:x\in X\}\big),\qquad
 C\le[2b(3k)^k]^{(2k-1)^2},\quad |X|\le\lfloor(k+1)/2\rfloor.          \tag{1}
\]
When either $a$ or $b$ is even, $X$ is empty and $G/M_0$ divides $2C$. This also holds for an odd coefficient pair if its explicit set $X$ is empty. In particular all seven possible coefficient ratios at length five have $X=\varnothing$, by the exact finite calculation in verify.py.

Under the one-way hypothesis $M(m,k)\mid M(n,k)$, for **every** $k\ge5$ satisfying
\[
                             \log m>120 k^2\log(3k),                        \tag{2}
\]
we obtain simultaneously
\[
               L_D/G>m^{k/10},\qquad L_H/G>m^{k/10}.                     \tag{3}
\]
Each projected block therefore has more than $k/11$ distinct prime bases at which its LCM valuation strictly exceeds the opposite one. The two sets of bases are disjoint. If equal LCMs of the original blocks exist in this range, they cannot propagate to one-way divisibility of the two projected blocks of length $2k-1$. The unmatched valuations in (3) concern those longer blocks. They leave possible equality of the two original length-$k$ LCMs open.

## Exact crossing calculation

Let $F(z)=\prod_{j=0}^{k-1}(z-k+1+2j)$. For a crossing $(s,t)$ set $x=s-t$, $y=-s-t$, so $|x|+|y|\le2k-2$ and $x,y$ have the same parity. Write $Z=2n+k+1$ and $W=2m+k+1$. The integer $g_{st}=\gcd(D_s,H_t)$ divides $Z-x=H_t-D_s$ and $W-y=H_t+D_s$. By $aF(W)=bF(Z)$ it divides the integer $E_{st}=aF(y)-bF(x)$. Define $C$ as the LCM of the absolute values of all nonzero $E_{st}$, with empty LCM one. Each factor in evaluating $F(x)$ or $F(y)$ has absolute value at most $3k-3$, giving the bound in (1).

If $E_{st}=0$ and $F(x)=0$, then $F(y)=0$. Write $x=k+1-2i,y=k+1-2j$ with $i,j\in[1,k]$. The crossing is exactly $s=j-i,t=i+j-k-1$, so $g_{st}=\gcd(B_j-A_i,B_j+A_i)\mid2\gcd(A_i,B_j)\mid2M_0$. If $E_{st}=0$ and $F(x)F(y)\ne0$ then $x,y$ have parity $k$: in the other parity, a nonroot has absolute value at least $k+1$ and two nonroots cannot satisfy $|x|+|y|\le2k-2$. Hence $F(x),F(y)$ are odd, forcing $a,b$ both odd. Let $X$ be the set of the signed $x$ at these latter crossings, each included only once. Here $g_{st}\mid Z-x$. Finally $G=\operatorname{lcm}_{s,t}g_{st}$ by prime valuations. This proves (1) except for its bound on $|X|$.

## Spacing of the exceptional first coordinates

For nonnegative integers $u\equiv k\pmod2$ put $f(u)=(u+k+1)/|u-k+1|$. Cancellation of consecutive factors gives
\[
           |F(u+2)|/|F(u)|=f(u)>1.
\]
Taking absolute values in $E_{st}=0$ and using $|F(-u)|=|F(u)|$ shows $u=|x|<v=|y|$, with $v$ uniquely determined by $u$. Also $u+v\le2k-2$. Write $v=u+2\ell$. For fixed $\ell\ge1$ the ratio $|F(u+2\ell)|/|F(u)|=\prod_{i<\ell} f(u+2i)$ strictly increases with $u$ along the admissible grid: the quotient of consecutive values is $f(u+2\ell)/f(u)>1$. In fact $u<k-1$ and $u<u+2\ell\le2(k-1)-u$, so the latter point is at most as far from $k-1$, with a strictly larger numerator. Thus two exceptional values $u_1<u_2$ must have $\ell_2<\ell_1$; indeed, assuming $\ell_2\ge\ell_1$ makes $\ell_1$ admissible at $u_2$, giving a strictly larger ratio there even before increasing the length. Since $v_2>v_1$, we get $u_2-u_1\ge4$.

The allowable $u$ lie between $0$ and $k-2$ with step two. For odd $k$ there are $(k-1)/2$ candidates before spacing and each chosen positive $u$ gives at most two signed $x$. This gives $2\lceil(k-1)/4\rceil\le\lfloor(k+1)/2\rfloor$. For even $k=2j$ there are $j$ candidates $0,2,\ldots,k-2$. If $j$ is even the signed count is at most $j$. If $j$ is odd, the maximum $(j+1)/2$ nonconsecutive choices requires including zero, which yields only one sign; fewer choices also give at most $j$ signs. This proves (1).

## Size of the two excesses

The elementary bounds archived in the dependencies give $1\le a<b\le \operatorname{lcm}(1,\ldots,k)/k<e^{1.1k}$ and $m<(k+1)b\Delta$ under one-way divisibility. Since $\Delta\ge k$, $D_s\ge\Delta-k+1\ge\Delta/k>m/[k(k+1)b]$, and $H_t>m$. The LCM of $r$ consecutive positive integers is at least their product divided by $(r-1)!$: at each prime-power level there are at most $1+\lfloor(r-1)/p^e\rfloor$ multiples. Thus each projected LCM exceeds $m^{2k-1}/\{[k(k+1)b]^{2k-1}(2k-2)!\}$. Also $M_0\le(2m)^k$ and $0<Z-x\le4m$ for every $x\in X$. Writing $h=|X|$, (1) now gives
\[
 \min(L_D/G,L_H/G)>m^{k-1-h}/B,
 \quad B=2^{k+1}4^h (2k-2)! [k(k+1)b]^{2k-1}[2b(3k)^k]^{(2k-1)^2}.
\]
For $k\ge5$, $k-1-h\ge(k-3)/2\ge k/5$. Also $\log B<12k^3\log(3k)$. Indeed $\log(2b)<k\log(3k)$, so the final power contributes less than $8k^3\log(3k)$; the factorial contributes at most $2k\log(3k)$, the preceding $k(k+1)b$ term less than $4k^2\log(3k)$, and the first two powers less than $3k\log(3k)$. Equation (2) gives (3). Each single prime power in a projected block is at most $H+k-1=m+n+2k\le 3m$, and $\log(3m)<1.1\log m$ under (2). Therefore more than $k/11$ prime bases contribute to each excess. This last statement concerns unequal valuations; a contributing base may occur at smaller exponent in the opposite block.

## Finite congruence model

For $k=5$, the verifier also constructs a disjoint pair near limiting slope $6^{1/5}$ by the Chinese remainder theorem. The exact ratios of product-to-LCM defects equal six, and a different prime cube divides every one of its 25 grid edges. Its exact product equation holds modulo the printed 608-bit modulus, the product of all chosen local moduli. The extra prime cubes $307^3$ and $311^3$ divide one projected LCM each, with their respective bases absent from the other. Direct computation gives unequal original LCMs and a nonzero integer $P(m)-6P(n)$. Thus finite congruence agreement, even with the actual periodic defect ratio and full grid incidence, leaves the exact integer product equation as a separate requirement. All conditions of the uniform size theorem above were proved independently of this example. The example does not realize its hypothetical one-way divisibility or its lower bounds on the size of every grid edge.
