# The eighth and ninth suppliers of every uncharged repeated part

Assume the zero-charge hypotheses and notation of [the seven-vertex theorem](FIFTH-SUPPLIER.md). Put $h=4X-3$, $D=128X-31$ and $F=256X-63$. **The vertex $F$ is an ordinary prime in the part and supplies $D$.** **The vertex $512X-127$ is also an ordinary prime in the part and supplies $F$.** Consequently $s\equiv209\pmod{210}$. This rules out the proposed base $s=22722839$.

We measure reciprocal path bounds in units of $1/(X-1)$. A vertex $v=aX-b$ on one of these paths contributes at most $1/a$. If the smallest possible parent multiplier at $v$ is $c$, then the remaining path beyond it contributes at most $2/(ca)$, as in the [previous path estimate](FIFTH-SUPPLIER.md). All coefficients below satisfy $c(a-b)\ge2$. All relevant small parent multipliers are odd powers of two. The seven known vertices contribute at most $127/128$.

## Forcing $F$

At $h$ the smallest possible multiplier is 128. If $G=128h-1=512X-385$ occurs, its multiplier-two predecessor would be $2G-1=1024X-771$. This is a multiple of 5 greater than 5, since $X\equiv4\pmod5$. The segment beyond $h$ then contributes at most $1/512+1/2048$. If $G$ is absent, the next multiplier at $h$ is at least 512 and the segment contributes at most $1/1024$. Thus the first bound applies in either case.

Suppose $F=2D-1$ does not occur. The multiplier-eight candidate at $D$ is $8D-1=1024X-249$. It is a multiple of 7 greater than 7, since $X\equiv2\pmod7$. Hence the next possible multiplier at $D$ is at least 32, bounding that segment by $1/2048$.

The terminal exponents $u+4$ and $u+6$ were excluded in the previous argument. The possible terminal of exponent $u+8$ and its whole path contribute at most $1/256$. Since $u\equiv2\pmod3$, the exponent $u+10$ is a multiple of 3 greater than 3. The remaining terminal paths therefore start at $u+12$ and contribute at most $1/3072$ by geometric summation. Adding all paths would give
$$
\frac{127}{128}+\frac{1}{512}+\frac{1}{2048}+\frac{1}{2048}
+\frac{1}{256}+\frac{1}{3072}=\frac{1535}{1536}.
$$
The actual normalized product gap exceeds this. Indeed $1-X^{1-q}>4095/4096$, and $1535/[1536(X-1)]<4095/[4096(X+1)]$ is equivalent to $X>4913$. This forces $F$.

## Forcing the ninth supplier

Suppose $2F-1=512X-127$ does not occur. The multiplier-eight candidate $8F-1=2048X-505$ is a multiple of 7 greater than 7, since $2048\equiv4\pmod7$, $X\equiv2\pmod7$ and $505\equiv1\pmod7$. The segment beyond $F$ is thus bounded by $1/4096$. Write $T=512X-1$ for the prospective terminal of exponent $u+8$. The eight known vertices contribute at most $255/256$.

If $T$ is absent, the remaining terminal paths start at $u+12$. Even allowing the weaker bound $1/1024$ for the segment beyond $F$, we obtain at most
$$
\frac{255}{256}+\frac{1}{512}+\frac{1}{2048}+\frac{1}{1024}
+\frac{1}{3072}=\frac{6143}{6144}.
$$
This contradicts the normalized product gap. Indeed $1-X^{1-q}>16383/16384$ and $6143/[6144(X-1)]<16383/[16384(X+1)]$ is equivalent to $5X>98293$.

If $G$ is absent, the segment beyond $h$ contributes at most $1/1024$. The segment starting at $T$, if present, contributes at most $1/512+1/8192$. Its multiplier-two candidate is $1024X-3$, divisible by 11 since $s\equiv4\pmod5$, $4^4\equiv3\pmod{11}$ and $1024\equiv1\pmod{11}$. Its multiplier-eight candidate is $4096X-9$, divisible by 5 since $X\equiv4\pmod5$. Both numbers exceed their divisors, so the next possible multiplier is at least 32. Including the segment beyond $F$ and every terminal path starting at $u+12$ gives at most
$$
\frac{255}{256}+\frac{1}{1024}+\frac{1}{4096}
+\frac{1}{512}+\frac{1}{8192}+\frac{1}{3072}
=\frac{24569}{24576}<\frac{6143}{6144}.
$$
Thus both $G$ and $T$ must occur if $2F-1$ is absent. The factors from the distinct paths ending at $r,t,T$ already give
$$
\frac{512X}{512X-385}\cdot\frac{256X}{256X-63}\cdot\frac{512X}{512X-1}>1+\frac1X.
$$
The first group uses $G,h,r$ and the second uses $F,D,C,B,k,t$. Each edge within these groups has only one ordinary child. Their terminals are distinct, and $T+1=512X$ has no odd factor. For the strict inequality, $(1-z)^{-1}>1+z$ for $0<z<1$ and $385/512+63/256+1/512=1$. The displayed product would exceed the whole part's weight $W<1+1/X$. This contradiction proves that $512X-127$ occurs.

## Residues of the prime-power exponent

The seven residues modulo 210 that equal 29 modulo 30 are 29, 59, 89, 119, 149, 179 and 209. Residue 119 would give $7\mid s$, impossible for a power of $q\ge11$. Residues 59 and 149 would give $7\mid2s+1$ and $7\mid2s+3$, respectively. For three more residues the table gives a proper divisor of a compulsory vertex.

| $s\bmod210$ | Compulsory vertex | Divisor $p$ | Order of 4 modulo $p$ | $4^s\bmod p$ |
|---|---|---|---|---|
| 29 | $512X-127$ | 113 | 14 | 4 |
| 89 | $64X-15$ | 71 | 35 | 8 |
| 179 | $128X-31$ | 29 | 14 | 5 |

Each order divides 210, so the residues in the last column hold throughout its row. It follows that $s\equiv209\pmod{210}$. This is a restriction on $s=q^{j-1}$.

For the previously singled-out base $s=22722839$, Python's `pow(4, 22722839, 58967)` gives 56088. Since $512\cdot56088-127=487\cdot58967$, the compulsory ninth vertex has a proper divisor. This last check does not require primality of 58967.
