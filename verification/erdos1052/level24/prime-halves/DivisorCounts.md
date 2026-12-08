# Counting the active divisors of a fixed odd multiplier

Fix an odd positive integer $t$ and an integer $k\ge0$. Put $X=53^{2^k}$, $C_1=(X+1)/2$, and $C_d=\Phi_{2d}(X)$ for odd $d>1$. Let $M$ count the divisors $d\mid t$ with $5\nmid d$ and $C_d\not\equiv1\pmod{11}$. The [component classification](ComponentSpectrum.md) gives the following exact count at each fixed level.

For primes $r\mid t$ write $E_r=v_r(t)$. Define

$$
D_4=\prod_{r\equiv4\ (5)}(E_r+1),\qquad
D_{23}=\prod_{r\equiv2,3\ (5)}(E_r+1).
$$

In these products and sums, only primes dividing $t$ occur. For each prime counted by $D_{23}$ choose an exponent $0\le\alpha_r\le E_r$. The weights are residues modulo 4,

$$
w_2(0)=w_3(0)=0,\qquad
w_2(\alpha)=\alpha+2,\qquad w_3(\alpha)=3\alpha+3\quad(\alpha>0).
$$

Let $H$ count all exponent vectors with $\sum_r w_{r\bmod5}(\alpha_r)\equiv-k\pmod4$. Let $L$ count those vectors counted by $H$ that have zero or one positive exponent. Then

$$
\boxed{M=D_4D_{23}-H+L.}
$$

Indeed, every divisor involving a prime $1\bmod5$ is inactive. Among the $D_4D_{23}$ remaining choices, every divisor containing a prime $4\bmod5$ is active. The index 1 and the powers of a single prime from classes 2 and 3 are also active. For a remaining index $d$, let $s\ge2$ be its number of distinct primes, $b$ the number from class 3, and $h=d/\operatorname{rad}(d)$. Inactivity is equivalent to $3^{s-2+b}2^kh\equiv-1\bmod5$. Taking exponents of the generator $2\bmod5$, with $3=2^3$ and $-1=2^2$, gives $k+\sum_r w_{r\bmod5}(\alpha_r)\equiv0\bmod4$. This removes exactly $H-L$ divisors. The correction is explicit,

$$
L=\mathbf1_{k\equiv0\ (4)}
+\sum_{r\equiv2\ (5)}\#\{1\le j\le E_r:\ j\equiv-k-2\ (4)\}
+\sum_{r\equiv3\ (5)}\#\{1\le j\le E_r:\ j\equiv k-1\ (4)\}.
$$

### A uniform bound and its sharpness

If fewer than two primes enter $D_{23}$, then $M=D_4D_{23}$. Otherwise

$$
M\ge D_4D_{23}-\lfloor D_{23}/2\rfloor+L.
$$

Give each exponent coordinate the uniform distribution on $0,\ldots,E_r$. For class 2 the weights for positive exponents cycle as $3,0,1,2$; for class 3 they cycle as $2,1,0,3$. In both classes the largest atom has mass at most $1/2$, with the sole exception of class 2 at $E_r=2$. To see this, check $E_r=1,2,3,4$ directly. Adding four to $E_r$ adds one copy of each residue, and for the exceptional $E_r=2$ its extension to $E_r=6$ already has largest mass $3/7$. Convolution with any independent distribution cannot increase the largest atom. If all coordinates are exceptional, the first two have sum counts $(4,0,1,4)$ in residue order $0,1,2,3$, out of nine choices. Thus $H\le\lfloor D_{23}/2\rfloor$ whenever there are at least two coordinates.

For sharpness take $t$ to be the product of $m\ge2$ distinct primes $3\bmod5$. Such primes are infinite by Dirichlet's theorem. Every nonzero exponent contributes 2. For $k\equiv0\bmod4$, the inactive divisors have positive even support size, giving $M=2^{m-1}+1$. For $k\equiv2\bmod4$, their support size is odd and at least three, giving $M=2^{m-1}+m$. Thus at each even level the fraction of active divisors can tend to $1/2$. At odd levels all divisors in this example are active.

### Exact refinement from symmetry

Suppose at least one class-3 prime has $E_r\equiv1\bmod4$. Its weights are equidistributed under translation by 2. Exponents 0 and 1 give weights 0 and 2, and the rest form full blocks of four residues. The counts for the sum of all coordinates inherit that symmetry. Set

$$
J=\begin{cases}
0 & \text{if some class-2 prime has odd }E_r,\\
2^{\#\{r\equiv3\ (5):\,E_r\ \mathrm{odd}\}} & \text{otherwise}.
\end{cases}
$$

This is the even-minus-odd count among all vectors, since these differences multiply across coordinates. The individual differences are 0 or 1 for class 2 according as $E_r$ is odd or even, and 2 or 1 for class 3 under the same alternatives. Splitting each parity total equally between two residue classes gives

$$
H=\frac{D_{23}+(-1)^kJ}{4},\qquad
M=D_4D_{23}-\frac{D_{23}+(-1)^kJ}{4}+L .
$$

In particular a squarefree multiplier containing one prime of each class 2 and 3 has $H=D_{23}/4$ at every level. Other prime factors of the multiplier are allowed in the exact formula above.

### Conditional bound on the binary exponent

Let $n$ be unitary perfect with 53 its only repeated odd prime, $a=v_2(n)\equiv2\bmod4$, and $v_{53}(n)=2^kt$ for $k\ge2$. Suppose $5\mid t$. Each of the $M$ active indices gives a disjoint pair of indices $d,5d$, since the former are all coprime to 5. Assume that **every** seed prime $p\not\equiv1\bmod11$ dividing any of these $2M$ components has seven successive prime halves under $v\mapsto(v+1)/2$. Then

$$
\boxed{a\ge80M+6.}
$$

The unitary identity is $\prod_{q\mid n}(1+q^{v_q(n)})=2n$, with $q$ ranging over primes. Put $R=(53^{2^kt}+1)/2$ and $B=2^a+1$. Every selected component divides $R\mid n$. The integer $R$ is odd and coprime to 53 and is therefore squarefree. Its cyclotomic components have disjoint prime factors. As in the component classification, $5\mid B$ and $3\mid5+1$ imply $11\nmid n$ by the second copy of 3 that $11+1$ would supply.

A seed is $1\bmod2^{k+1}$ by the exact order of $53^t$ modulo that seed; in particular it exceeds 5. It cannot be 53. On a prime half path neither 5 nor 53 can occur later, since their predecessors would be 9 or 105. Nor can 3 or 2 then occur. Each of the eight vertices, numbered 0 to 7 from its seed, is thus an ordinary odd prime. Its successor divides $n$, so the eighth half also divides $n$, regardless of primality. For $j=0,\ldots,8$ all nine residues $1+(p-1)2^{-j}\bmod11$ must be nonzero. The ten powers of 2 modulo 11 exhaust all units. For a seed different from 1 modulo 11 the only missing index for a zero is 9, so $p\equiv1-2^9=6\bmod11$.

The residue 6 has order 10 modulo 11. Write $C_d\equiv6^u$ with $1\le u\le9$. Since $C_{5d}\equiv C_d^{-1}$, that component is $6^{10-u}$ modulo 11. The first component has at least $u$ distinct seed primes congruent to 6, and the second has at least $10-u$. Their other seeds, if any, are 1 modulo 11. All selected pairs thus yield at least $10M$ seeds with seven prime halves.

Their eight-vertex paths are disjoint. Each decreases strictly, and an equal pair of descendants can be traced backward along the unique predecessor $2v-1$ to equal seeds or to a seed that is a proper descendant. The second possibility gives that seed twice in the unitary product, once from the component of 53 and once from that of its ordinary prime predecessor. Its square cannot divide $n$. This gives $80M$ distinct odd prime divisors outside $\{3,5,53\}$.

Each of the $80M$ path primes supplies a factor of 2 in the unitary product. The three separate components from 3, 5 and 53 supply at least four more, since $3+1=4$. Thus $a+1=v_2(2n)\ge80M+4$. The next integer $a\equiv2\pmod4$ satisfying this inequality is $80M+6$.
