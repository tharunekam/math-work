# Left extensions of a centered row window

For $m\ge1$ an anchored witness consists of ages $s<t$ with $x(s,j)=x(t,j)$ for $-m+1\le j\le m$, and $x(s,-m)\ne x(t,-m)$. A window here has an absolute spatial center at zero. In the existing age range $0\le s<t\le65{,}540$ the following are the first witnesses in order of increasing $t$, then $s$.

| $m$ | $s$ | $t$ | $m$ | $s$ | $t$ | $m$ | $s$ | $t$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 3 | 6 | 99 | 145 | 11 | 1178 | 1408 |
| 2 | 1 | 5 | 7 | 98 | 144 | 12 | 5507 | 9723 |
| 3 | 0 | 4 | 8 | 97 | 143 | 13 | 10134 | 10910 |
| 4 | 16 | 30 | 9 | 334 | 368 | 14 | 13451 | 30612 |
| 5 | 25 | 52 | 10 | 1179 | 1409 | 15 | 7752 | 45987 |

All 65,541 windows on $[-15,16]$ in this prefix are distinct. Because every larger inner window contains this interval, no larger $m$ has a witness within these ages. Restricting the ages to 0 through 4095 gives exactly $m=1,\ldots,11$. Each reported witness also yields a common length-$m$ center word at the two ages and unequal next center bits, as the script checks directly. The observations give no upper bound on the globally attainable lengths.

A witness at $(m,s,t)$ with $m\ge2$ yields another at $(m-1,s+1,t+1)$ by the local rule. Inside the narrower interval all three predecessors agree. Immediately to its left only the left predecessor differs, which flips the output. This explains the consecutive chains at lags 46 and 230. Conversely, suppose $s,t>0$ witness length $m$. The pair $s-1,t-1$ witnesses length $m+1$ exactly when its two eastern boundary bits at sites $m,m+1$ agree between the rows. For sufficiency, knowing these two equal bits and the equal outputs at sites $m,m-1,\dots,-m+1$ recovers the preceding equal input bits by left permutivity. The unequal outputs at $-m$ then force unequal inputs at $-m-1$.

The fixed family $(2^k,2^{k+1})$ gave no witness of any positive length for $0\le k\le15$. At lag 46 the first 4096 rows reach length eight, while the later interval in which both ages lie between 4096 and 65,540 reaches length seven. The computations identify no construction of unbounded witnesses.

Run `python check_anchored.py` to reproduce `anchored-receipt.json`. It includes the matching word in west-to-east order and the differing bit values for each witness, along with the fixed-family checks.
