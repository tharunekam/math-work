# Extending a prescribed Sidon prefix with dense square-root peaks

For each integer $K\ge2$, every prescribed finite positive Sidon prefix extends to a single infinite Sidon set $A$ with both inequalities below. Here $A(N)$ counts its positive members through $N$.

* At every sufficiently large cutoff, $N\le2048K^2 A(N)^4$.
* At arbitrarily large cutoffs, $(K-1)^2N\le2K^2 A(N)^2$.

The peak coefficient $(K-1)/(K\sqrt2)$ approaches $1/\sqrt2$ across these choices. The set can depend on $K$. For example, $K=4$ already guarantees $A(N)\ge3\sqrt N/(4\sqrt2)$ at arbitrarily large cutoffs.

## One extension

Suppose the old set lies in $[1,D]$. Bertrand's postulate gives a prime $K(D+1)<p\le2K(D+1)$. Take the full Ruzsa Sidon block of $p-1$ points, with width $M=p(p-1)$. A primitive root $g$ modulo $p$ gives the representatives $r_i\equiv i\bmod(p-1)$ and $r_i\equiv g^i\bmod p$. If two pair sums agree, the residues of the two field elements have the same sum and product, which determines the pair. The first congruence recovers each index.

Translate the block by $M+D+1$. The sums of two old points, an old point and a new one, or two new points lie in disjoint intervals. Delete the larger endpoint of every upper pair whose difference is among $1,\ldots,D$. Each positive difference occurs at most once in a Sidon block, so at most $D$ points are lost. The deletion makes mixed sums unique and preserves the entire prescribed prefix. The new cap is at most $2p^2$. The new set contains at least $p-1-D$ points, hence $K A(2p^2)\ge (K-1)p$.

## Between peaks

If the preceding prime is $p$ and the present count is $C$, then $p\le2C$ and the old cap is at most $8C^2$. The next prime is at most four times $K$ times that old cap. The next cap is consequently at most $2(32KC^2)^2=2048K^2C^4$, controlling every intervening cutoff. The stages are increasing sets. Their union preserves the finite prefix and every verified pair-sum condition.

The regression enumerates the sums in sixteen two-stage chains at $K=2,3,4,5$ and checks the density boundaries for every intervening cutoff. The sharp all-cutoff exponent required for Erdős 39 is still open.
