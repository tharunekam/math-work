# A cyclic ruler gives compatible dyadic blocks through scale 119

For each $0\le j\le119$, there is a Sidon block $B_j\subset[2^j,2^{j+1})$ of size $k_j=\lceil 2^{j/2}/(j+2)^2\rceil$. The positive differences within different blocks are disjoint. The 120 blocks contain 198,303,818,030,881 marks in total. The last block contains 55,681,894,275,207 marks. This certificate verifies a finite existence construction. The earlier four-band construction supplies closed formulas for individual marks through scale 113 in a different family. [Earlier explicit blocks](band-rulers.md)

## The cyclic construction

Use the earlier family through scale 71. Its used positive differences form a set $F$ of size $D=\sum_{j<72}\binom{k_j}{2}=88,234,131,281,658$. Fix the prime $p=214,495,485,790,429$, the primitive root $g=2$, and $m=p(p-1)$. For $i=0,\ldots,p-2$ take the unique residue $x_i$ modulo $m$ with
$$
x_i\equiv i\pmod{p-1},\qquad x_i\equiv g^i\pmod p.
$$
This is Ruzsa’s cyclic Sidon construction. If $x_i-x_j=x_u-x_v\ne0$ modulo $m$, reduction modulo $p-1$ gives $d=i-j=u-v$ modulo $p-1$. The class $d$ is nonzero since the indices are distinct modulo $p-1$. Reduction modulo $p$ gives $g^j(g^d-1)=g^v(g^d-1)$, hence $j=v$ and $i=u$. In particular every nonzero directed difference has at most one representation.

Use the remaining $v$ ruler marks as vertices of a graph. For every $d\in F$ join the endpoints of the unique ordered pair with difference $d\bmod m$ if such a pair exists. A zero residue gives no edge. There are at most $D$ undirected edges. Each edge forbids both orientations of that pair. A graph on $v>0$ vertices with at most $D$ edges has an independent set of size at least
$$
A(v)=\max\left(v-D,\left\lceil\frac{v^2}{v+2D}\right\rceil\right).
$$
For the first bound delete one endpoint of each edge. For the second, randomly order the vertices and keep each vertex that precedes all its neighbors. The kept set is independent; its expected size is $\sum_x(1+\deg x)^{-1}\ge v^2/(v+2D)$ by Cauchy–Schwarz.

For scale $j$, put $b=\min(2^j,m)$. Every ruler mark belongs to precisely $b$ of the $m$ cyclic intervals of length $b$. Some such interval therefore contains at least $\lceil b A(v)/m\rceil$ independent marks. If this count is at least $k_j$, choose $k_j$ of them. Subtract the interval start modulo $m$, take the integer representatives in $[0,b)$, and translate them by $2^j$. This yields a block in the required interval. A positive integer difference of its marks reduces to the same oriented cyclic difference as its two source marks. It cannot be an element of $F$. Equal positive differences in any two new blocks would identify both original ordered endpoints. Remove the selected marks permanently, so distinct blocks have disjoint source ranks. Within each new block the same uniqueness is equivalent to Sidonicity. The unselected vertices, including all those omitted from this step’s independent set, remain available for later steps.

## Integer certificate

Process the short windows $72,\ldots,95$ in increasing order. Every subsequent window can accommodate a complete cycle. Process those windows in decreasing order $119,118,\ldots,96$. Start at $v=p-1$ and subtract exactly $k_j$ after each successful bound. The smallest margin occurs at scale 72, where the interval bound supplies 12,959,667 marks for a quota of 12,549,211. After the last allocation 16,191,701,246,863 ruler marks remain. The verifier derives the sizes by integer binary search and recursively certifies primality and the order of 2. Run `python3 cyclic_horizon.py --json` to reproduce all 48 rows and the prime certificates. [Executable certificate](cyclic_horizon.py)

The bounded encoder from the earlier coded construction also applies to this witness. With $f(j)=(-1)^j j$, the map $E(a)=475a+f(\lfloor\log_2a\rfloor)$ gives a single finite Sidon set with all 198,303,818,030,881 encoded marks. Indeed, the tag ranges from $-119$ to $118$; the diameter of the pair-tag interval is $474$. The encoded sum therefore gives the tag sum modulo 475 and then the original sum exactly. Those two data recover the unordered block labels, and the separation of the block differences gives the Sidon property. This statement concerns one finite set. An all-scale family satisfying the same cardinality condition remains open. [Bounded decoder](coded-horizon.md)
