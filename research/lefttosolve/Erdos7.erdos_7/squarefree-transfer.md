# Transferring a distinct cover to squarefree moduli

Suppose residue classes with distinct odd moduli $m>1$ cover the integers. The following construction converts certain such families into squarefree distinct odd covers, for arbitrarily many classes.

## Grouping digits

Let $L$ be the least common multiple of the moduli. The Chinese remainder theorem and base-$p$ expansion identify a residue modulo $L$ with one digit in $\{0,\ldots,p-1\}$ for each slot $(p,j)$ with $1\le j\le v_p(L)$. The class of a modulus $m$ fixes exactly the digits with $j\le v_p(m)$.

Group slots having the same incidence across the given family of moduli. Explicitly, two slots $(p,j)$ and $(r,k)$ are grouped together when, for every modulus $m$ in the family, $p^j\mid m$ if and only if $r^k\mid m$. For each group $G$, write $b_G=\prod_{(p,j)\in G}p$ for the size of its tuple alphabet. Every class either fixes all digits of $G$ or fixes none.

Suppose the groups can be assigned distinct odd primes $q_G\le b_G$. For each group choose an injection from $\{0,\ldots,q_G-1\}$ to its tuple alphabet. Given any integer $y$, use those injections on the residues $y\bmod q_G$ to specify all the old digits and thus an integer residue $x(y)\bmod L$.

Consider a class $a\bmod m$. If a tuple it prescribes is outside the image of its group's injection, its preimage is empty. Otherwise its preimage prescribes one residue modulo $q_G$ for each group $G$ that it fixes. The Chinese remainder theorem makes this a single class modulo the product of those primes. Every such product is odd, squarefree, and greater than one. Distinct original moduli have different sets of fixed slots by unique factorization. Because each fixed slot set is a union of complete groups, the surviving classes have different group sets and hence distinct new moduli. Every $y$ belongs to some surviving preimage since the original classes cover $x(y)$.

## Consequence of the squarefree theorem

The assignment of primes exists exactly when, for every group capacity $t$,

$$
\#\{G:b_G\le t\}\ \le\ \#\{q:q\text{ is an odd prime},\ q\le t\}.
$$

Necessity follows by counting. For sufficiency, order the groups by nondecreasing capacity and assign the $i$-th group the $i$-th odd prime. The inequality at that group's capacity ensures the assignment fits.

Balister, Bollobás, Morris, Sahasrabudhe and Tiba proved that squarefree distinct covering systems with all moduli greater than one must contain an even modulus. Their theorem excludes the constructed cover. Thus every hypothetical odd distinct cover must violate the displayed count inequality at some capacity. [Algebra & Number Theory 15 (2021), 609–626](https://doi.org/10.2140/ant.2021.15.609)

The criterion can also be applied to any finer grouping for which the classes fix complete groups. For example, for each $p$ list only the positive valuations actually occurring, $e_1<\cdots<e_s$, with $e_0=0$. Consecutive blocks of digits then have capacities $p^{e_i-e_{i-1}}$. If no modulus has $v_3(m)=1$ and the smallest positive ternary valuation is 2, the first ternary block admits any odd prime at most 9. Treating every digit as a separate group yields the simpler sufficient condition $\sum_{p\le t}v_p(L)\le\#\{q\le t:q\text{ odd prime}\}$ at every prime dividing $L$.

For example, all divisors of $3\cdot11^2\cdot23^3$ admit the separate-digit assignment, so none can form an odd distinct covering system. The number and size of the moduli need not be bounded in advance. Periods with a capacity deficit remain unresolved by this reduction. This argument uses the published squarefree theorem as an external mathematical input.
