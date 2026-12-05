# A uniform compulsory prefix and its prime divisors

In the [free odd-support component at binary level one](PERIODIC-SHORT-SUCCESSOR.md), assume the index $d$ is non-squarefree, put $s=d/\operatorname{rad}(d)$ and $F=s+1$, and write
\[
p_i=1+2^{i-2}(4^F-1).
\]
Every $p_i$ with $3\le i\le20160$ is a prime in the component.

Indeed, $315\cdot8192\mid F$, so all the periods below divide $F$. If $b=\nu_2(F)$ then every dyadic first successor of $h=4^F-3$ has rank $1\pmod {2^{b+1}}$ and consequently $1\pmod {16384}$. Freeze this path inside a tested window only when the entire window misses $1\pmod {16384}$. If the window intersects that class, retain all the original choices. The nondyadic continuation and all post-horizon choices retain their original upper bounds. This single test is valid simultaneously for **every** $b\ge13$. With $13\le j\le20160$, $D\le72$ and $F\ge2{,}580{,}480$, the strict size condition $4^{F-1}>9\cdot2^{j+D+2}$ of [the first-omission theorem](PERIODIC-FIRST-MISSING.md) holds throughout.

| Period | Depth | Starts tested | Survivors | Search nodes | Independent nodes |
|---:|---:|---:|---|---:|---:|
| 1260 | 48 | 2520 classes | $j\equiv1,3,433,1153\pmod{2520}$ | 12556 | 11448 |
| 2520 | 24 | 30 | 5041, 5043, 10081, 10083, 15121, 15123 | 2231 | 2240 |
| 5040 | 24 | 6 | same six | 650 | 651 |
| 10080 | 24 | 6 | same six | 650 | 651 |
| 10080 | 48 | 6 | 10081, 10083 | 1812 | 1895 |
| 40320 | 72 | 2 | none | 936 | 936 |

The node count depends on subset traversal order because viable relaxations stop at their first surviving continuation. An independent signed-integer implementation agreed on every candidate outcome. Run `node uniform_supplier_prefix.mjs` and compare [the exact output](uniform-supplier-prefix-replay.json). No actual first omission is possible in the claimed interval.

## The extra divisibility from a full orbit

The modulus-11 argument for unary supplier chains is an instance of a general observation. If the consecutive $p_3,\dots,p_J$ are prime and $\ell$ is an odd prime below them such that $2$ is a primitive root modulo $\ell$ and $\ell-1\le J-2$, then $(\ell-1)/2\mid F$. Otherwise $4^F-1$ is invertible modulo $\ell$. As $i$ runs from $3$ to $J$, some $2^{i-2}$ equals $-(4^F-1)^{-1}\pmod\ell$, which gives the proper divisor $\ell\mid p_i$. We conclude $4^F\equiv1\pmod\ell$, and the multiplicative order of $4$ is $(\ell-1)/2$.

For $J=20160$, all 846 such primes $\ell\le20159$ give an order least common multiple of 3,426 bits and 1,032 decimal digits, starting $109557985500421515582094093822104136721848093$. Therefore $F>10^{1031}$. The parent computation independently obtained the same counts and leading digits by comparing complete multiplicative orbits with factor tests on $\ell-1$. With $L=2s=2(F-1)$, [the dyadic subtree estimate](DYADIC-SUBTREE-TAIL.md) gives $\log_2 n>\tfrac32 L^2>6(10^{1031}-1)^2$ in this component class.
