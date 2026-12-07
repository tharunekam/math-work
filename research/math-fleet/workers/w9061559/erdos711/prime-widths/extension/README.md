# Exact prime matching widths at 61, 67, 71, 73, and 79

The width counts integer slots, including both endpoints of the chosen list. The results extend the [table through 59](../PrimeWidths.md). Each lower bound has an explicit integer start and an exact enumeration of its deficient row family. Each upper bound covers every translate by exhaustive enumeration of independent prime residue classes. The family search and the union-mask dynamic program produce the same boundary independently.

| Prime cutoff | Exact width | First integer in a failed interval of one fewer slot | Bad-row neighborhood, zero-based |
|---:|---:|---:|---|
|61|118|3,541|58|
|67|123|17,766,078,550|34, 40, 81, 93, 101|
|71|134|4,691|66|
|73|142|5,113|70|
|79|177|83,705,703,838|50, 56, 58, 117, 129|

## A six-prime obstruction from equal gaps

Suppose $p_i$ and $p_i+\delta$ for $1\le i\le3$ are six distinct primes at most $n$, where $\delta>0$. Let $p_*=\min_i p_i$. Then
\[
 h_{\mathbb P}(n)\ge 3p_* .
\]
To see this, choose $x$ by CRT so that $x+\delta\equiv0\bmod p_i$ and $x\equiv0\bmod(p_i+\delta)$ for every $i$. Use the $3p_*-1$ integers $x+t$ with $\delta-p_*+1\le t\le\delta+2p_*-1$. For the row $p_i$, every available hit must have $t=\delta$ or $t=\delta+p_i$: the preceding and following hits are outside the interval. The row $p_i+\delta$ can only hit $t=0$ or $t=\delta+p_i$ by the same inequalities. Thus the six rows have at most five neighbors. A common multiple of all six primes may be added to $x$ to make all entries positive.

This template attains the exact upper bound at three cutoffs. At 59 take $p_i=37,41,53$ and $\delta=6$. At 67 take $41,53,61$ with gap 6. At 79 take $59,61,67$ with gap 12. The witnesses returned by the search may use the reversed interval orientation.

For comparison, two successive primes $p<q$ always yield the lower bound $2p$ at cutoff $q$. A block of $2p-1$ consecutive integers centered at a multiple of $pq$ gives both rows only its center. That lower bound is exact at cutoffs 61, 71 and 73.

## Replay

From this directory run the following.

```sh
node phase_search_extended.js > /tmp/prime-width-boundaries.json
cmp boundaries.json /tmp/prime-width-boundaries.json
python3 ../independent_check.py boundaries.json > /tmp/prime-width-independent.json
cmp independent.json /tmp/prime-width-independent.json
```

The first program searches all eligible row families and phases, with immediate pruning at the Hall cardinality. The second processes primes in order and retains the largest row count for each occupied-slot mask. Its direct divisibility check reconstructs each lower witness independently. These five new upper checks are computational and do not rely on a Lean receipt.
