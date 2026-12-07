# A complete two-site Sidon graft and its translation dependence

Let the prescribed Sidon seed be $F=\{0,t\}$, $t\ge1$, and adjoin all sites $C+\lfloor\lambda b\rfloor$ from every nonnegative integer Sidon donor. The slope is at least 1 and the shift puts the entire donor after the seed. Throughout take $C>2t+2$, so purely old pair sums cannot meet shifted sums.

## Choosing the integer translation

The least achievable slope over all such integer $C$ is
$$
\lambda_{\rm free}(t)=
\begin{cases}
4-1/q_0,&q_0=\min\{q\ge1:4q-1\mid(t-1)\text{ or }4q-1\mid(t+1)\}\ \text{exists},\\
4,&\text{otherwise}.
\end{cases}
$$
For $t=1$, divisibility of zero is interpreted in the usual way. The smallest possible value is 3, attained for every $t\not\equiv0\bmod3$. The limiting superior as $t\to\infty$ is 4.

Subtract the common tag $C$. The two one-donor tags are $0,t$, of continuous width 1 each; the two-donor tag is $C$, of continuous width 2. They have disjoint interiors in physical space, so an irrational universal slope is at least 4 by [residue packing](RoundedGraftResiduePacking.md). For a reduced rational $p/q$ the three integer blocks have lengths $q,q,2q-1$. Thus a safe slope below 4 must have $p=4q-1$, and these blocks must tile the whole cyclic group of order $p$. The two $q$-site blocks must be adjacent because the complement is one contiguous block. Their endpoints differ by $qt$, so adjacency says $qt\equiv\pm q\bmod p$, equivalently $t\equiv\pm1\bmod(4q-1)$. Conversely, in this case select $qC\bmod p$ as the endpoint of the remaining $2q-1$ sites. Since $q$ is a unit, a suitable integer $C>2t+2$ always exists.

If no such divisor exists, $4\nmid t$: otherwise $t\ge4$ and $t-1=4(t/4)-1$ would be a divisor. At integer slope 4 the two unit blocks at $0,t\bmod4$ are distinct and one may place the third unit block at a remaining residue. This proves the formula. Along $t=N!$ every fixed modulus $4q-1$ eventually divides $t$, hence fails to divide $t\pm1$. This proves the stated limiting superior and gives an explicit sequence needing growing denominator for any improvement below 4.

## Keeping the canonical translation $C=3(t+1)$

Write $\lambda_{\rm fixed}(t)$ for the least universal real slope with exactly this $C$. Then
$$\liminf_{t\to\infty}\lambda_{\rm fixed}(t)=7/2,\qquad
\limsup_{t\to\infty}\lambda_{\rm fixed}(t)=5.$$
For every sufficiently large $t$, an explicit safe rational is
$$\lambda=\frac{2t+1}{2\lfloor(t-2)/5\rfloor+1}=5+O(1/t).$$
There are also infinitely many distinct exact fixed-translation optima below 5. For every prime $p=5q-3$ with $q\ge2$, the optimum equals $p/q$ on an arithmetic progression of $t$.

For the proof set $\epsilon=1/q$ for a reduced rational slope $p/q$, and $\epsilon=0$ for an irrational one. Replace each rational residue site by the half-open circle interval of length $1/q$ ending at that site. Packing now asks for three arcs of lengths $1,1,2-\epsilon$, ending respectively at $0$, $u=t\bmod\lambda$, and $v=(3u+3)\bmod\lambda$. Write $v=3u+3-j\lambda$ with integer $j\ge0$. The volume bound is $\lambda\ge4-\epsilon$.

If the circular order of the endpoints is $0,u,v$, then $u\ge1$, $u\le\lambda-3+\epsilon$, and $u+2-\epsilon\le v\le\lambda-1$. For $j=0$ these imply $\lambda\ge7$. For $j\ge2$ the inequalities give $2\lambda\le2u+1+\epsilon\le2\lambda-5+3\epsilon$, impossible. At $j=1$, comparison of $u\ge(\lambda-1-\epsilon)/2$ and $u\le\lambda-3+\epsilon$ gives $\lambda\ge5-3\epsilon$. In the opposite order $0,v,u$, we have $u\ge3-\epsilon$, $u\le\lambda-1$ and $2-\epsilon\le v\le u-1$. The case $j=0$ is impossible, $j=1$ forces $\lambda\ge2u+4$, $j=2$ gives $u\le\lambda-2$ and hence $\lambda\ge5-\epsilon$, and $j\ge3$ contradicts $u\le\lambda-1$ and $v>0$. Thus every safe slope satisfies
$$\lambda\ge\max(4-\epsilon,5-3\epsilon).$$
No integer slope 3 works with this $C$: the tags $C$ and $2C$ coincide modulo 3. Denominators $q\ge2$ give $\lambda\ge7/2$, and $t\equiv1\bmod7$ attains $7/2$ because its residues equal those of the seed $t=1$.

For the displayed upper set $n=\lfloor(t-2)/5\rfloor$, giving $u=t-n\lambda=(\lambda-1)/2$. Since $\lambda\ge5$, the third endpoint equals $u+2\le\lambda-1$. This packs even the full continuous widths. Along $t=N!$, every fixed rational $p/q$ eventually fails because the two-site donor $\{0,tq/p\}$ has rounded gap $t$. Thus the denominators of bounded optimal rational slopes tend to infinity, and the lower bound gives limiting superior 5.

Finally take $p=5q-3$ prime, $q\ge2$. Choose $t$ divisible by every positive integer less than $p$ and such that $qt\equiv2q-2\bmod p$; the Chinese remainder theorem permits an arithmetic progression of such $t$. At $\lambda=5-3/q$ the second endpoint is $u=2-2/q$ and the third ends at $\lambda-1$, with $v-u=2-1/q$. All three arcs pack. A smaller rational slope would need a denominator smaller than $q$ by $\lambda\ge5-3/q'$, and hence a numerator less than $p$. It therefore fails from the old gap $t$ as above. A smaller irrational slope would violate the lower bound 5. Infinitely many primes in the progression $2\bmod5$ exist by Dirichlet's theorem. The first examples are $7/2,17/4,37/8$. These limiting values and periodic examples concern the explicitly specified translation rules.
