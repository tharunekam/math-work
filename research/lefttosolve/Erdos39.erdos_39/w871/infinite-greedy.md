# A cubic bound for an infinite Sidon sequence

The computable sequence `mark` is positive and strictly increasing. If two pairs of its elements have equal sums, they agree up to exchanging the two summands, including when a summand is repeated. Its zero-based terms satisfy
$$
a_n\le 1+n+n^2+n^3.
$$
Consequently its first $k$ elements lie in $[1,k^3]$, and its counting function satisfies $A(X)\ge\lfloor X^{1/3}\rfloor$ for every positive integer $X$. This gives an unconditional lower counting exponent of at least $1/3$. The near-square-root lower bound in Erdős 39 remains open.

For a finite list of $n$ existing marks, exclude every existing mark, every $\lfloor(a+b)/2\rfloor$, and every truncated difference $\max(0,a+b-c)$ of existing marks. The concatenated list has exactly $n+n^2+n^3$ entries, counting repetitions. Scanning upward from 1 finds a positive integer outside it by $1+n+n^2+n^3$. A new double cannot equal an old pair sum because of the midpoint exclusions. A new mark plus an old mark cannot equal an old pair sum because of the triple exclusions. Two sums involving the new mark are compared by cancellation. Induction gives the Sidon property at every finite stage, and four arbitrary terms lie together in one such stage.

The exclusions persist as the list grows. Every smaller positive integer was already excluded when an earlier mark was chosen. The earlier mark itself is excluded at the next step, so successive marks strictly increase. For $i<k$, the elementary inequalities $1+i+i^2+i^3\le(i+1)^3\le k^3$ give the counting bound. The Lean theorem `cubic_cutoff` gives the injection of $\mathrm{Fin}(k)$ into these elements explicitly.

[Lean source](InfiniteGreedy.lean) · [Native Lean verification and axiom report](infinite-greedy-kernel.json)
