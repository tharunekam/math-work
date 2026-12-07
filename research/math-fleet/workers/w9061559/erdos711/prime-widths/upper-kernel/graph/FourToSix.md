# Hall inequalities for four, five and six primes in 111 consecutive integers

**Proposition.** Let $I$ consist of 111 consecutive integers. If $D$ is any set of $k$ distinct primes at most 59, with $k=4,5,6$, then at least $k$ integers in $I$ are divisible by a member of $D$.

Number the positions from 0 through 110. We allow any one residue class modulo each prime $p$ as its eligible positions, independently across the primes. An actual interval starting at $z$ uses residue $-z\bmod p$. Write $A_p$ for these positions, $h_p=|A_p|$, and $U=\bigcup_{p\in D}A_p$.

## Edges between consecutive hits

Each $A_p$ is an arithmetic progression of difference $p$ and has at least $\lfloor111/p\rfloor$ elements. If $p\le17$, that row alone supplies at least six positions. We may therefore assume that all selected primes are odd and at least 19. Two distinct rows meet at most once. A positive difference of two shared positions would be divisible by $pq$ and at most 110, whereas $pq>110$.

Make a graph on $U$ by joining consecutive positions in each row. Every edge from the $p$-row has absolute difference $p$. The graph is simple because different row labels give different edge lengths. It is bipartite because every edge joins an even position to an odd one. Its number of edges is

$$
E=\sum_{p\in D}(h_p-1).
$$

A bipartite graph on $v$ vertices has at most $\lfloor v^2/4\rfloor$ edges, by multiplying the sizes of the two sides. Only 59 can have a single hit, since every other prime is at most 53. Only $41,43,47,53,59$ can have at most two hits, since primes at most 37 have at least three.

## Four rows

Suppose $|U|\le3$. At least three of the four rows have two or more hits, so $E\ge3$. A bipartite graph on at most three vertices has at most two edges. More directly, if one row has at least three hits, some *other* row has at least two, since at most one of the other three is a singleton. Their intersection has at most one position, and their union has at least $3+2-1=4$.

## Five rows

Suppose $|U|\le4$, so $E\le4$. At least four rows contribute an edge, and equality is forced. Exactly one row has one hit and each of the other four has exactly two. A row with four or more hits and any other nonsingleton row together occupy at least $4+2-1=5$ positions.

The singleton is the 59-row. The four two-hit rows have labels $41,43,47,53$. Equality in the bipartite edge bound forces $K_{2,2}$ because the two sides must have two vertices each and all four edges must be present. Going around its cycle, the signed edge lengths telescope to zero. Thus a subset of $41,43,47,53$ must sum to half their total, namely 92. A singleton is too small, three labels total at least 131, and the possible two-label sums are $84,88,90,94,96,100$. There is no such subset.

## Six rows

Suppose $|U|\le5$, so $E\le6$. At least five rows have two or more hits. At least one of those has three or more, since only five primes can have at most two hits. Thus $E\ge6$. Equality forces one singleton, four doubletons and one triple. A row with four hits would contribute two further edges beyond the five indispensable edges and give $E\ge7$.

The 59-row is the singleton. The two-hit rows have the four distinct labels $41,43,47,53$. The three-hit row has a prime label $P\in\{29,31,37\}$. Primes at most 23 have at least four hits, and all five primes greater than 37 are already assigned. Write the triple as $x-P,x,x+P$.

A bipartite graph on at most five vertices with six edges must be $K_{2,3}$, so $x$ has degree two or three.

- If $x$ has degree two, its incident edges are precisely the two edges of length $P$. Removing $x$ leaves $K_{2,2}$ with edge labels $41,43,47,53$. The signed-sum computation for five rows excludes this cycle.
- If $x$ has degree three, there is another vertex $z$ on the same two-vertex side. It is adjacent to both $x-P$ and $x+P$. Let $a,b$ be the lengths of these two edges. They are distinct members of $\{41,43,47,53\}$ since each of those labels occurs exactly once. Two points at distances $a,b$ from $z$ on the integer line are separated by either $a+b$ or $|a-b|$. Their actual separation is $2P\in\{58,62,74\}$, whereas $a+b\ge84$ and $|a-b|\le12$.

Both degrees contradict the assumed deficiency. This proves all three Hall inequalities for every assignment of the row phases.

The proof gives a further consequence. For each selected prime one may independently place a progression of exactly $\lfloor111/p\rfloor$ terms and step $p$ anywhere on the integer line. Its diameter is less than 111, so two rows of primes at least 19 still meet at most once. The edge counts, parity and signed-length exclusions above apply with no common ambient interval. Thus any four, five or six of these freely translated progressions have a union of at least that many sites.
