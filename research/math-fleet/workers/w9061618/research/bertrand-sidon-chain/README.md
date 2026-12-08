# One Sidon extension with two density bounds

Let $A(N)$ count the positive members of $A$ through $N$. Every finite positive Sidon set prescribed up to a cutoff extends to one infinite Sidon set satisfying

* $N\le256 A(N)^4$ at every sufficiently large integer cutoff.
* $N\le4 A(N)^2$ at arbitrarily large cutoffs.
* $A(N)^4\le N$ at other arbitrarily large cutoffs.

Start at a cap $D\ge 2$ containing the seed. Bertrand's postulate supplies a prime $D<p\le 2D$. Attach the $p$ translated Erdős–Turán points $2p^2+2pi+(i^2\bmod p)$, for $0\le i<p$, and set the new cap to $4p^2$. The untranslated points are Sidon and their successive gaps exceed $p$. The three pair-sum bands are disjoint, and the gap bound prevents a repeated mixed sum. All old points persist. At each new cap at least $p$ points have appeared, giving the square-root bound. If the following prime is $q$, then $q\le 8p^2$. Every cutoff between the two caps is at most $4q^2\le 256p^4$ and has at least $p$ points. The seed affects only the threshold.

The fourth-power order is sharp for this construction. At $N=(4p^2)^2$, the next block has yet to start, since its least element is $2q^2$ with $q>4p^2$. Each later block starts even farther out. There are at most $D+p<2p$ old and newly attached points together, so $A(N)^4\le (2p)^4=N$. Thus this same set has lower logarithmic density exponent $1/4$ and upper logarithmic density exponent $1/2$, using the Sidon difference bound for the universal upper estimate.

A separate finite gluing result works for arbitrary Sidon blocks. From an upper block delete the larger endpoint of each realized forbidden positive difference. Each difference determines at most one ordered pair. The loss is at most the number of forbidden differences, even when several select the same endpoint. For a Sidon lower set of size $m$, this costs at most $\binom m2$ upper points under the separated-band inequalities.

The regression checks both extreme primes in each of two successive Bertrand intervals for every Sidon subset of $[1,6]$. It tests every unordered sum including diagonals, the prescribed prefix, both endpoints, and every intervening cutoff via the maximum on each constant-count interval. The native workflow checks the symbolic assertions independently. This gives all-cutoff exponent $1/4$. Erdős 39 asks for exponents arbitrarily close to $1/2$ on the same set and remains open.
