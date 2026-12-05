# Twelve compulsory primes in the uncharged cyclotomic part

Use the hypotheses of [the ninth-vertex theorem](EIGHTH-SUPPLIER.md). Write $X=4^s$, $r=2X-1$, $h=4X-3$, and
$$
p_k=2^kX-(2^{k-2}-1)\qquad(k\ge3).
$$
Then $r,h,p_3,\ldots,p_{12}$ are twelve distinct ordinary primes in the part. The prime $h$ supplies $r$, and each $p_{k+1}$ supplies $p_k$. The preceding theorem gives the result through $p_9$ and gives $s\equiv209\pmod{210}$.

Let $W=(1+1/X)/(1+X^{-q})$ be the product of $(v+1)/v$ over all the part's ordinary primes. Denote by $S$ the sum of $1/(v+1)$ over these primes, multiplied by $X-1$. Expanding the complementary product, or just applying the union bound, gives
$$
S\ge(X-1)(1-1/W)
=\frac{X-1}{X+1}(1-X^{1-q})>1-3/X.
$$
The last inequality follows from $(X-1)/(X+1)>1-2/X$ and $X^{1-q}<1/X$. Here $X\ge4^{209}$. All estimates below use these same units. As in the preceding theorem, a vertex $aX-b$ contributes at most $1/a$. If its parent multiplier must be at least $c$, all later vertices of that path contribute at most $2/(ca)$ provided $c(a-b)\ge2$. The permissible multipliers below $X$ are $2,8,32,128,512,2048,8192,\ldots$. Distinct terminal paths partition the selected forest. To bound the contribution of all terminals of rank at least $m$, where the ranks $m,m+2,\ldots$ represent numbers $2^mX-1,2^{m+2}X-1,\ldots$, sum the whole-path geometric bounds to get $(8/3)2^{-m}$.

## The excess beyond the shorter chain

The earlier seventh-vertex argument excludes multipliers $2,8,32$ at $h$. A multiplier 128 would give $G=512X-385$. The two distinct paths through $G,h,r$ and $p_9,\ldots,p_3$ alone would contribute weight
$$
\frac{512X}{512X-385}\frac{512X}{512X-127}>1+1/X>W,
$$
since $385/512+127/512=1$ and $(1-y)^{-1}>1+y$ for $0<y<1$. Thus $G$ is excluded even when it is considered together with all the intervening long-chain vertices. Nor is $512h-1$ prime. Indeed $X\equiv4\pmod5$ gives $h\equiv3\pmod5$ and $5\mid512h-1$. The least possible multiplier beyond $h$ is therefore 2048. The additional short-path contribution is at most $1/4096$.

The terminal ranks $5,7,11$ were excluded in the ninth-vertex argument. The rank-nine exponent $2s+9$ is a multiple of 7 greater than 7. Thus every terminal outside the paths of $r,p_3$ has rank at least 13. Their total is at most $1/3072$.

## Vertices ten and eleven

If $p_{10}=2p_9-1$ is absent, the parent multiplier at $p_9$ is at least 8, so the three parts of $S$ outside the nine known vertices give
$$
S\le\frac{511}{512}+\frac1{4096}+\frac1{2048}+\frac1{3072}
=\frac{12277}{12288}.
$$
This contradicts the lower bound, so $p_{10}$ occurs. If $p_{11}$ is absent, the same argument starting at $p_{10}$ yields
$$
S\le\frac{1023}{1024}+\frac2{4096}+\frac1{3072}=\frac{6143}{6144}.
$$
Thus $p_{11}$ occurs.

## Vertex twelve

Suppose that $p_{12}=2p_{11}-1$ is absent. There are four contributions to $S$.

1. The eleven known vertices contribute at most $2047/2048$.
2. Beyond $h$, if $U=2048h-1=8192X-6145$ occurs, its prospective next vertex $2U-1$ is a multiple of 5, since $4096h-3\equiv0\pmod5$. Hence this segment contributes at most $1/8192+1/32768$. If $U$ is absent, the multiplier at $h$ is at least 8192, giving the smaller bound $1/16384$.
3. Beyond $p_{11}$ the multiplier 8 is also excluded. Indeed $8p_{11}-1=16384X-4089\equiv0\pmod7$ since $s\equiv2\pmod3$ and $X\equiv2\pmod7$. Hence the multiplier is at least 32 and the segment contributes at most $1/32768$.
4. The rank-13 terminal $T=8192X-1$, if present, is $2\pmod5$. If the next vertex is $2T-1$, its own multiplier cannot be 2 since $4T-3$ is a multiple of 5. This path contributes at most $1/8192+1/16384+1/65536$. If $2T-1$ is absent, the segment beyond $T$ contributes at most $1/32768$, which gives a smaller bound. All terminal paths of ranks at least 15 contribute at most $1/12288$.

Every excluded multiple above is greater than the displayed divisor. Adding the bounds gives
$$
S\le\frac{2047}{2048}
+\frac1{8192}+\frac1{32768}+\frac1{32768}
+\frac1{8192}+\frac1{16384}+\frac1{65536}+\frac1{12288}
=\frac{196603}{196608}.
$$
The deficit $5/196608$ exceeds $3/X$. This contradiction forces $p_{12}=4096X-1023$ as an ordinary prime. Since $p_{12}+1=2p_{11}$, it supplies $p_{11}$ in the same part.
