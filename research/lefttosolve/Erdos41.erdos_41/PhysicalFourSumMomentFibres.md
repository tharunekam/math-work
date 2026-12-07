# Moment variation among equal physical four-sums

Let $A$ be a finite $B_3$ set of $n$ integers in an interval of diameter $N$. Translate the interval to $[0,N]$. For a four-element multiset $X$ supported on $A$, write $S=\sum_{x\in X}x$, $p_j(X)=\sum_{x\in X}x^j$ and
$$
 H(X)=\frac{8p_3(X)-6Sp_2(X)+S^3}{3}.
$$
This integer is invariant under translating all four sites. For every nonzero $h$ the fibre has size at most $d(|h|)$, the ordinary number of positive divisors. For every fixed $S$ and every integer $h$, the number of such multisets with $H(X)=h$ is $O_\epsilon((1+N)^\epsilon)$. For $h=0$ the number is at most one.

In particular, if $N\le Dn^3$, at most $O_{D,\epsilon}(n^{-1+\epsilon})$ of all ordered pairs $(X,Y)$ of four-element multisets having equal physical sum can agree in **both** their square and cube moments. The same bound holds for the weaker test $H(X)=H(Y)$. More generally, allowing error $|H(X)-H(Y)|\le L$ multiplies the bound by $2\lfloor L\rfloor+1$. The statements apply to every finite cubic-span row independently of any extension to an infinite set.

## Factorization and counting

For an ordering $x_1,x_2,x_3,x_4$, set
$$
 u=x_1+x_2-x_3-x_4,\qquad v=x_1+x_3-x_2-x_4,\qquad
 w=x_1+x_4-x_2-x_3 .
$$
The four numbers $4x_i-S$ are $u+v+w$, $u-v-w$, $-u+v-w$, and $-u-v+w$. The sum of their cubes is $24uvw$. Expanding in the original variables gives $H(X)=uvw$ and shows that it is symmetric. For fixed $S$, even a single value $|u|$ determines the original four-multiset: the complementary two-site sums are $(S+|u|)/2$ and $(S-|u|)/2$, and each has a unique pair representation on $A$. When $h\ne0$, $|u|$ must be a positive divisor of $|h|$. This proves the bound $d(|h|)$. For representations on four distinct sites the three absolute imbalances are distinct and separate those representations even across different partitions, giving the sharper bound $\lfloor d(|h|)/3\rfloor$ for these representations alone. Since $|h|\le8N^3$, the elementary divisor bound $d(m)\ll_\epsilon m^\epsilon$ gives the claimed fibre estimate. If $h=0$, two pairs in the four-tuple have the same physical sum. The $B_2$ property, obtained by padding the two pairs to triples, makes their multisets equal. Thus $X=\{a,a,b,b\}$, and $S/2=a+b$ determines the pair uniquely.

There are $T=\binom{n+3}{4}$ four-element multisets. Their physical sums lie in $4N+1$ integer slots, giving at least $T^2/(4N+1)$ ordered equal-sum pairs. The number with $|H(X)-H(Y)|\le L$ is at most $O_\epsilon(T(2\lfloor L\rfloor+1)(1+N)^\epsilon)$. Division proves the estimates after reducing the exponent in the divisor bound. This proof admits an explicit finite bound by replacing the asymptotic fibre factor with $\max(1,\max_{1\le m\le8N^3}d(m))$.

## Disjoint alternatives and modular tests

Fix $\delta>0$. All but $O_D(n^{-\delta})$ of the multisets $X$ belong to physical sum fibres of size at least $n^{1-\delta}$: the other fibres together contain at most $(4N+1)n^{1-\delta}$ multisets. Distinct multisets in a physical four-sum fibre have disjoint sets of sites, since cancellation of a common site leaves a $B_3$ equality. Consequently each of these typical $X$ has $n^{1-\delta-o(1)}$ alternatives at its same physical sum, with pairwise distinct values of $H$ and disjoint supports. The bound holds before any averaging over scales.

For equal physical sums with different moment pairs, at most one shift $z\in\mathbb Q$ can restore the cubic identity $\sum (x-z)^3=\sum(y-z)^3$, since the difference equals $\Delta p_3-3z\Delta p_2$. Consequently the average fraction of equal-sum pairs preserving the shifted cube over any $K$ distinct rational shifts is at most $K^{-1}+O_{D,\epsilon}(n^{-1+\epsilon})$.

For a family of $K$ distinct primes $\ell\ge P>1$, compare the square and cube moments modulo $\ell$. When $H(X)\ne H(Y)$, both comparisons can pass only at primes dividing $3(H(X)-H(Y))$. Its nonzero absolute value is at most $48N^3$. The average acceptance probability is at most
$$
 \frac{\log(48N^3)}{K\log P}+O_{D,\epsilon}(n^{-1+\epsilon})
$$
for $N\ge1$. This is a collective obstruction to exact finite-field models for the four-sum coincidences of a dense integer row.

## Sharp divisor order on finite rows

For any $m\ge1$, take $m$ triples of independent base-8 places
$$
 (u_i,v_i,w_i)=(8^i,8^{2m+i},8^{5m-2i}),\qquad 0\le i<m .
$$
The $3m$ places are distinct: the third range starts above $3m$. Every triple has product $8^{7m}$. For each triple put its four signed tetrahedron vertices $u_i+v_i+w_i,\ u_i-v_i-w_i,\ -u_i+v_i-w_i,\ -u_i-v_i+w_i$ into the integer set. A common translation makes them nonnegative. Each block has the same physical sum and skew $H=64\cdot8^{7m}=2^{21m+6}$, so $d(H)=21m+7$.

The union of these $4m$ sites is $B_3$. Equality of two three-site sums gives coefficients between $-6$ and 6 at every base-8 place; the largest nonzero place would dominate all lower places. Thus in each block the difference of the two multiplicity vectors lies in the kernel of its three-by-four sign matrix. That integral kernel consists of the constant vectors. A nonzero multiple would require four terms on one side, which the equality excludes. This verifies both the linear-in-divisor-count sharpness and the appearance of $m$ genuinely disjoint alternatives. The physical diameter in this family is exponential in $m$.

Both square and cube moments can also be preserved by a nondiagonal physical equality on a $B_3$ set. The eight-site row is $[0,57,111,193,672,748,820,871]$. Its submultisets $[57,111,748,820]$ and $[0,193,672,871]$ have identical first three power sums. Thus eliminating all nondiagonal coincidences, as happens on some particular rows, would be too strong. The [finite receipt](receipts/physical-four-sum-moment-fibres.json) records this example, the known rank-19 and rank-20 rows, and integer-coordinate checks on the growing same-skew construction.

## Equal balanced partitions in arbitrary even tuple length

Let $A$ be any $B_k$ set of integers, and $X$ a multiset of $2k$ sites with physical sum $S$. Distinguish the $2k$ positions temporarily. Define $B_k(X)$ as the product, over all unordered partitions into two $k$-position parts $I,J$, of $|\sum_I x_i-\sum_J x_j|$. The product is unchanged by permutation or translation. Every one of those magnitudes $d$ recovers $X$ from $S$, since the two $k$-sums $(S\pm d)/2$ uniquely recover their two multisets. If the product is positive, taking any canonical partition therefore injects its fixed-$S$ fibre into the positive divisors of $B_k(X)$. If the product is zero, $X$ is the double of the unique multiset with $k$-sum $S/2$. This proves the same divisor-count bound at every $k$; the four-site case identifies its signed version with a polynomial in the first three power sums.

In particular take any $B_h$ row with $n$ sites in diameter $N\le Dn^h$, and fix $k\le h$ with $2k>h$. It is also $B_k$. Write $t=\binom{2k}{k}/2$. All partition products are at most $(kN)^t$, and each of the $O_k(N)$ physical sum fibres has at most $O_{k,\epsilon}(N^\epsilon)$ rows with a given product. Since there are $\binom{n+2k-1}{2k}$ rows, Cauchy–Schwarz as above shows that the fraction of physical coincidences of $2k$-sums additionally preserving the balanced partition product is $O_{D,h,k,\epsilon}(n^{h-2k+\epsilon})$. This includes every odd $h=2k-1$ at the first tuple length beyond Sidon uniqueness.

## An obstruction for varying prime moduli on growing prefixes

If the entire $n$-site row satisfies $a_i-a_1\le Di^3$ and $\ell$ is a prime with $\ell>48(Dm^3)^3$, apply the preceding test to its first $m\le n$ sites. On that prefix, preservation of both square and cube moments modulo $\ell$ implies preservation of $H$ in the integers. Hence the success fraction is $O_{D,\epsilon}(m^{-1+\epsilon})$. The conclusion is uniform under all invertible affine changes of the parameter modulo $\ell$, because on equal physical sums the second moment difference transforms by $u^2$ and the third moment difference transforms by $u^3\Delta p_3+3u^2v\Delta p_2$ under $x\mapsto ux+v$.

It follows that for every family with fixed $D$ and both $n,\ell\to\infty$, some prefix of diverging size has modular moment success fraction tending to zero. For example use $m=\min(n,\lfloor(\ell/(96D^3))^{1/9}\rfloor)$ once this is positive. The assertion addresses the direction from actual integer equalities to chart equalities and allows the prime and affine reparameterization to change with the row.
