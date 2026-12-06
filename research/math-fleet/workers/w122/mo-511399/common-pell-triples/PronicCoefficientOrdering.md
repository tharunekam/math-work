# Complete ordering by largest coefficient

Consider the primitive family in [PronicFamilySpectrum.md](PronicFamilySpectrum.md). Its regularity test in the two signs is equivalently

    n(n+1)−1 divides Qε(j) = 4j²+(4+2ε)j+ε.

For every $j\ge1$, $Q_\epsilon(j)>0$. If $n\ge 2j+2$ then $n(n+1)-1>Q_+(j)\ge Q_\epsilon(j)$, so the necessary and sufficient divisibility fails. Conversely, the first possible positive index across both signs is exactly $\lfloor n/2\rfloor$ for every $n\ge2$. For even $n=2j$, $Q_-(j)=n(n+1)-1$. For odd $n=2j+1$, $Q_+(j)=n(n+1)-1$. The case $n=1$ has first positive index one in both signs.

Write $c=t S_j^2-1$ as in the companion proof. For any positive integer $h$, $c\le10^h$ implies $j\le 2h+1$ since $S_j\ge2^j$ and $t\ge2$. Thus the two elementary bounds on $j,n$ give an exhaustive ordering by coefficient for **every** member of the family. Within a fixed branch and residue class, $c$ increases strictly. The replay computes each candidate $c$ by exact matrix powering. Its bit-length prefilter uses the lower bound $S_j\ge r^{j-1}$ and an integer comparison. All products used to reconstruct CRT classes at $h=1000$ are below the exact integer limit of binary64.

There are exactly **1,930** eligible signed parameter triples with $c\le10^{1000}$, among all positive $n,j$. The largest $n$ is 193, the largest $j$ is 652. For every one, the complete interval $2\le x\le 2^{24}=16,777,216$ was checked, a total of **32,380,024,950** tests. Each modular table encodes 32 adjacent candidate inputs in a word. After intersecting the square-residue conditions, only 37 candidates remain across the entire census. Integer square roots recover the possible inputs and direct comparisons with the four guaranteed heights pick out exactly 666 on Dujella's published triple and 145 on Petričević's published triple. The coefficient cutoff and input cutoff in this result both apply.

Run `node coefficient-order-spectrum.mjs` to reproduce the counts and all positive rows. The published examples and the six-input problem are recorded in [Dujella's list, Problem 1.5](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf).
