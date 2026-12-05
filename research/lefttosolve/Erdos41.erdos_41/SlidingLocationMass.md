# A joint bound for the locations and lengths of windows with few large gaps

Let $f(0)<f(1)<\cdots$ be an infinite $B_3$ sequence with $f(i)\le[d(i+1)]^3$, $d\ge1$. Write $g_j=f(j+1)-f(j)$. For $K,p\ge0$ and exponent $v$, let $E_v$ consist of all starting ranks $b$ for which $[b,b+2^v)$ contains at most $p$ ranks with $g_j>K4^v$.

For $J>8192d(p+1)$ the following holds across **all** nonnegative starting ranks:

$$
 \sum_{v=J}^{2J}\frac{|E_v|}{2^v}
 \ \le\ 2^{21}d(p+1)(K+1).
$$

The formal statement applies to any finite duplicate-free collection $S$ of exceptional pairs $(v,b)$. With $U=2^{2J}$ it gives the integer inequality $\sum_{(v,b)\in S}2^{2J-v}\le U\cdot2^{21}d(p+1)(K+1)$. Taking finite subsets establishes the displayed all-locations bound. At a single, possibly nondyadic length $m\ge4096d(p+1)$, at most $524288d(p+1)(K+1)m$ starting positions have at most $p$ gaps exceeding $Km^2$.

## Counting across location and scale

In each of four exponent pieces choose $u$ as in the proof of the sliding multiplicity theorem, and use a common ticket budget $X=2^{2u}$. A window at exponent $v$ receives an anchor interval $[e_v,2e_v)$, where $e_v=\lfloor 2^v/(2048d(p+1))\rfloor$. Its long stretches each provide a middle-rank interval inside the window. Every deficient window contributes at least $X/(524288d(p+1))$ distinct integer signed values in $[-KX,0]$.

At different exponents the anchor intervals are disjoint. For two distinct windows at the same exponent their middle ranks are disjoint whenever the windows themselves are disjoint. Triple uniqueness then permits a joint charge over **all exceptional windows in the collection**, even when there are many at the same exponent. The four pieces together give $2^{21}d(p+1)(K+1)$ as an upper bound on the total number of selected windows if the windows at each individual exponent are pairwise disjoint.

To remove the disjointness restriction, assign a color $z$ between $0$ and $U-1$. For this color select those $(v,b)$ for which $z\equiv b\pmod {2^v}$. Distinct starts with the same residue at the same length are at least $2^v$ apart, so the joint bound applies to every color separately. The pair $(v,b)$ occurs in $U/2^v$ colors. Its explicit color list is $b\bmod 2^v+2^vi$ for $0\le i<2^{2J-v}$. Injecting each such token into its color and original pair proves the integer bound without averaging or rounding.

The kernel declarations are **SlidingGlobalLocations.all_origins**, **SlidingLocationSpectrum.bound**, and **SlidingLocationMass.mass**. The first two have receipts in location-spectrum-check.json and the last in sliding-location-mass-check.json. Each uses the standard Lean axioms. These statements constrain the distribution of gaps under the cubic cap in Erdős 41.
