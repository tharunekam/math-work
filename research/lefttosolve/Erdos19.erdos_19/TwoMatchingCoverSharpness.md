# The number of pairs outside two matching covers

Let a linear family on an $n$-element ground set contain a family $P$ of two-element supports and two heavy supports $B,C$. Assume the pairs disjoint from $B$ form a matching, and likewise for $C$. Write $K$ for the pairs meeting both. Then

$$3(|P|-|K|) \leq 2(n-|B\cap C|).$$

In particular, when $|K|\leq n$, the total pair count is at most $n+\lfloor 2(n-|B\cap C|)/3\rfloor$.

Let $x,y,z$ be the numbers of pairs meeting only $B$, only $C$, and neither, respectively. Let $O$ be the complement of $B\cup C$. Each $B$-only pair has one endpoint in $B\setminus C$ and one in $O$, since it meets $B$ at most once. These pairs and the $z$ pairs inside $O$ all miss $C$, so their endpoints are distinct. Thus $x\leq |B\setminus C|$ and $x+2z\leq |O|$. Interchanging $B,C$ gives $y\leq |C\setminus B|$ and $y+2z\leq |O|$. Adding both exterior bounds to twice the two side bounds gives

$$3(x+y)+4z \leq 2(|B\setminus C|+|C\setminus B|+|O|)=2(n-|B\cap C|).$$

The stated result follows from $|P|-|K|=x+y+z$. [Lean upper bound](TwoMatchingCoverBound.lean)

## Equality with three heavy supports

For every integer $m\geq4$, take $n=3m$ distinct indices in three classes $B=\{b_i\}$, $C=\{c_i\}$, and $O=\{o_i\}$ with $i\in\mathbb Z/m\mathbb Z$. The three heavy supports are $B$, $C$, and $D=\{b_0,c_0,o_0\}$. The pairs are

- $\{b_i,c_{i+j}\}$ for each $i$ and $j\in\{1,2,3\}$.
- $\{b_i,o_{i+1}\}$ and $\{c_i,o_{i+1}\}$ for each $i$.

The three positive offsets are distinct and nonzero modulo $m$, including when $m=4$. Distinct row indices determine distinct $B$-endpoints. The $3m$ first pairs are therefore all distinct. Their endpoint classes distinguish them from each of the other two pair families. The only possible pairs inside $D$ are $\{b_0,c_0\}$, $\{b_0,o_0\}$, and $\{c_0,o_0\}$. The nonzero offsets exclude each of them. No pair has both endpoints in $B$ or both in $C$. The heavy supports themselves meet pairwise in zero or one element. These facts verify linearity of the full family.

Each of $B,C$ misses one of the two $m$-edge exterior matchings. Addition by one is a permutation of the indices, so each of those families is a matching. Precisely $3m=n$ pairs meet both heavy supports. There are $5m$ pairs overall, giving $3(5m-3m)=2n$. Thus the bound with disjoint $B,C$ is attained for arbitrarily large $n$.

Neither $B$ nor $C$ alone qualifies as a matching cover with at most $n$ residual pairs. Each meets $4m>n$ pairs. The third support $D$ misses at least two crossing pairs in row $i=1$ with nonzero column index. That row has three distinct column indices, of which at most one is zero. The missed pairs share $b_1$, so they are not a matching. No heavy support meets every pair. The example separates the simultaneous matching cover from the one-heavy, pair-count, and two-common-transversal cases.

To realize these supports in an Erdős–Faber–Lovász clique configuration, give every support a distinct shared vertex and place it in the cliques indexed by its elements. A row or column index belongs to four pairs, its heavy class, and possibly $D$, for at most six incidences. An exterior index belongs to two pairs and possibly $D$. Thus every clique has at most six shared vertices. Pad it to size $3m$ with new vertices belonging only to that clique. Distinct cliques share at most one vertex by linearity. Joining the vertices within each clique gives the original type of configuration.

The smaller $n=8$ separation example includes direct finite rank, intersection, and padding checks. [Eight-index example](MatchingCoverExample.lean)
