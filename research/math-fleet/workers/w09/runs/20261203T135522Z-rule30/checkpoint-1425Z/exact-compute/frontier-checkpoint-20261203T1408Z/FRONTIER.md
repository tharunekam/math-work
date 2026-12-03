# First discrepancy between the dyadic west-frontier sample and the center

For every integer $k\ge2$ and every $0\le r\le18$, put $H=2^k$. Then

$$x(H+r,-H)\ne c(r)\quad\Longleftrightarrow\quad r=18.$$

This refutes the candidate identity $x(2^k+r,-2^k)=c(r)$ for all fixed offsets at sufficiently large scales. The result compares a moving western site with early center values. The prize asks about the arbitrarily late behavior of the center itself.

## Finite certificate

Pack the row of age $t$ with site $-t$ in bit zero, increasing eastward. Its low 19 bits form an autonomous state $q_t$, since a new bit at depth $j$ uses only previous bits at depths $j-2,j-1,j$. In Python notation the update is `q = ((q << 2) ^ ((q << 1) | q)) & 0x7ffff` from $q_0=1$. The moving sample $x(H+r,-H)$ is bit $r$ of $q_{H+r}$, and $c(r)$ is bit $r$ of $q_r$.

Direct iteration gives $q_{18}=\mathtt{0x13a13}$, whose bit 18 is zero. The states at times 20 through 24 in order are

$$\mathtt{0x1e713},\quad \mathtt{0x4737b},\quad \mathtt{0x53a13},\quad \mathtt{0x3967b},\quad \mathtt{0x1e713}.$$

The repeated state proves period four at every time from 20 onward. For every $k\ge2$, time $H+18$ is at least 22 and is 2 modulo 4. Its row has low 19 bits $q_{22}=\mathtt{0x53a13}$, whose bit 18 is one. For offsets 0 through 17, the same four-cycle verifies every $k\ge5$ by comparing bit $r$ of $q_r$ with bit $r$ of $q_{20+(r\bmod4)}$. Direct checks for $k=2,3,4$ complete the stated range.

The larger finite strip of width 101 reaches an eight-cycle at time 134. Its full discrepancy vector over $0\le r\le100$ stabilizes from $k=6$, with 43 discrepancies. This confirms how soon the candidate fails and does not establish a trend at larger offsets. Both finite orbits are reproduced by `python check_frontier.py`. The proof of the 19-bit result uses only its 24 distinct states.
