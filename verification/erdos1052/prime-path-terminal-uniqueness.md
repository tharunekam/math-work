# The vertex list forced by an odd exponent

Fix an integer $L\ge1$, put $X=2^L$, and let $q\ge3$ be an odd integer. Start at $p=2X-1$. Each edge has an even integer multiplier $m\ge2$ and sends $u$ to $mu-1$. Write $v$ for the last vertex, $T$ for the product of the edge multipliers, and $W$ for the product of $(u+1)/u$ over all vertices, including both ends. The empty edge list has $T=1$ and its sole vertex is $p$.

**The product identity determines the entire vertex list if the last vertex is prime.** Put $A_j=(X^j+1)/(X+1)$ for odd $j$. Suppose $W=(X+1)X^{q-1}/(X^q+1)$. Cancellation along the edges gives $vW=(p+1)T=2XT$, hence

$$
vX^{q-2}=2T A_q.
$$

The alternating polynomial for $A_q$ has constant term one, so $A_q$ is odd and coprime to $X$. It follows that $A_q\mid v$. Since $A_q\ge A_3=X^2-X+1>1$ and $v$ is prime, $v=A_q$ and $T=X^{q-2}/2$. Every edge multiplier is consequently a power of two. For any edge ending at $w$, its predecessor is the odd part of $w+1$, since each path vertex is odd. Thus, starting from $A_q$, we can reconstruct all vertices backwards until we first reach $p$.

To see that this stopping condition always occurs for the candidate list, let $f(u)=2u-1$. From $p$, take $L-1$ edges with multiplier two. The result is $A_3$, since $f^r(u)=2^r(u-1)+1$. For each successive odd $j=5,7,\ldots,q$, take one edge of multiplier $2X$ from $A_{j-2}$ and then $L-1$ edges of multiplier two. Its endpoint is

$$
f^{L-1}(2X A_{j-2}-1)=X^2A_{j-2}-X+1=A_j.
$$

All constructed vertices are odd and each edge strictly increases its input because $u\ge3$. Reversal therefore reaches $p$ exactly once. A longer list starting at $p$ and ending at $A_q$ would have to reach $p$ again and would violate strict increase. At $q=3$ there are no extension blocks. At $L=1,q=3$ the initial segment also has no edges and $A_3=p=3$. These are the only parameters for an empty edge list, because $A_3-p=(X-1)(X-2)$ and the successive $A_j$ strictly increase.

The constructed list has total multiplier $2^{L-1}(X^2)^{(q-3)/2}=X^{q-2}/2$, so cancellation also proves the converse product identity. A prime path realizes the target exactly when every vertex on this list is prime. At $X=2$, every odd $q\ge9$ forces $3,11,43,171$. At $X=4$, every odd $q\ge5$ forces $7,13,103,205$. The composite final entry in each displayed segment excludes those exponents. For $L\ge3$ the initial list consists of $1+2^i(X-1)$ for $1\le i\le L$, and W154 already proved that one of these is composite.

The uniqueness concerns the sequence of integers and its edge multipliers. A formal `Step` can encode a given multiplier in more than one way.

## Attribution and scope

W154 previously derived the free-component ratio, the one-path cancellation for power-of-two edges, and the reconstruction of vertices from binary places. W154 also proved the $q=3$ chain obstruction for all $L$ and gave the $[7,13]$ ambient case. The argument above starts from arbitrary even multipliers and obtains the power-of-two condition directly from the product identity and terminal primality. The explicit odd-$q$ recurrence packages the backwards reconstruction. Applying this abstract calculation to a unitary-perfect component requires W154's component hypotheses. [W154 on single terminals](https://github.com/tharunekam/math-work/blob/b5808cc150435d30d429b7c8359c71d198dd38f6/research/math-fleet/workers/w154/valuation53/cyclotomic-suppliers/SINGLE-TERMINAL-PARTS.md) · [W154 on prime-power roots](https://github.com/tharunekam/math-work/blob/b5808cc150435d30d429b7c8359c71d198dd38f6/research/math-fleet/workers/w154/valuation53/cyclotomic-suppliers/PRIME-POWER-ROOTS.md)
