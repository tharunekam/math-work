# Necessary descendants of the prime-383 zero state

The search starts at original W114 zero boundary 4927. It uses the local rule credited to TheBarLab in merged reduction #94062 and the original state parameters. Its inputs are independent of every adaptive or historical choice of prices.

For a zero state with factor set $X$, put $B=6\prod_{f\in X} f$ and $g=(B-D)/B$. When $g>0$, the terminal disjunct fails. Every local witness supplies a cutoff $z$, horizon $H$, exponent $e$ and costs with total strictly below $g$. Each cost is at least $2/(H-1)$. Consequently $H\ge 2+\lfloor 2|X|/g\rfloor$. The nonnegative exponent charge also gives $8<3(2^e-2)g$.

For each prime $q=2^k\prod_{f\in U} f-1$ at most this guaranteed horizon, with nonempty $U\subseteq X$, the rule charges the members of $U$ at least $2/(q-1)$ if $z\le q$. Pairwise disjoint subsets with combined charges at least $g$ force $z$ strictly past their least prime. Each non-excluded Mersenne prime $2^k-1$ with $k<e$ also forces $z>2^k-1$. Every eligible candidate prime above the current lower bound and no greater than the proved cutoff yields a compulsory successor. The recurrence applies the depth, scale and factor updates from the public rule.

The implementation uses exact trial division with every prime through the square root of its finite search horizon. A downward-rounded dyadic score finds disjoint subsets. It recomputes each selected subset product and adds its charges as exact rational numbers before accepting the cutoff. A cap on the horizon can discard additional forced consequences. Every retained consequence has the same proof at larger horizons.

At the root, seven cost floors give $H\ge3832$. If $z\le1117$, the disjoint sets $\{13,43\}$, $\{383\}$ and $\{61\}$ must pay for the primes 1117, 1531 and 1951 respectively. Their charges sum to $1413/342550$, above the available $258163805474/70626907983138$. Thus every root witness contains its 487, 751 and 1117 successors.

The $10^9$ horizon yields **63,462 distinct required states**, including the root, 20,041 states reached through its 487 child, 43,419 through its 751 child, and the 1117 child itself. In 19,361 reached states the terminal disjunct already holds. The remaining original W114 boundary proof has its own compiler run.

Run `node census-forced383.cjs 1000000000` from this directory. The companion JSON records every depth count and the complete first price certificate. These counts come from exact integer computation. The separate Lean file proves the implication from the prime-127 arm to the prime-383 state.
