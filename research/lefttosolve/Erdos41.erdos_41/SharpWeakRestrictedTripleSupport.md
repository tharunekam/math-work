# Sharp leading loss for restricted sums of a six-distinct weak triple set

Let $A$ be a finite set in an abelian group with injective doubling, $n=|A|$. Assume no two triples involving six distinct elements of $A$ have equal sums. Write $S$ for the set of sums of three distinct elements. Then
\[
                    \binom n3\ \le\ 2|S|+38n^2.                 \tag{1}
\]
The coefficient $2$ is asymptotically sharp already in $\mathbb Z$. In particular $A\subset[1,N]$ implies $n\le(36N)^{1/3}+231$, and in a finite group of odd order $Q$ one obtains $n\le(12Q)^{1/3}+231$. These are bounds on the six-distinct relaxation $B_3^*$; they do not solve the unrestricted infinite $B_3$ density problem. For the finite weak-set terminology and prior bounds see [Timmons, *Upper and lower bounds on $B_k^+$-sets*](https://arxiv.org/abs/1306.4941).

## Centered collisions contribute quadratically

Let $r(s)$ count unordered pairs of different elements with sum $s$. Within each class the pairs are disjoint. Every vertex $x$ occurs in at most nine classes with $r(s)\ge3$. To prove it, fix one such $s=x+b$ and select two other disjoint pairs $P_1,P_2$ of that sum. Consider another such class $t=x+c$. At most four $t$ have $c\in P_1\cup P_2$. Otherwise, among the at least three pairs representing $t$, choose a pair $Q$ avoiding $b,c$, since these two vertices exclude at most two pairs. If $Q$ missed either $P_i$, the equality $\sum P_i+c=\sum Q+b$ would use six distinct elements. Thus $Q$ takes one element from each $P_i$, giving at most four other possible values $t$. Including $s$ proves the bound. Consequently
\[
                         \sum_{s:r(s)\ge3} r(s)\le9n/2.        \tag{2}
\]

For a fixed restricted triple sum, its representing three-element edges meet pairwise in exactly one vertex, because they cannot be disjoint and two shared points would determine the third. A centered family of multiplicity at least three, after deleting its common vertex $a$, gives pairs of some common sum $s$ with $r(s)\ge3$. The total number of triples in all such centered families is at most $n\sum_{r(s)\ge3}r(s)\le9n^2/2$.

A centerless family has at most four edges. In the four-edge case three spokes pass through one vertex and their remaining pairs have the same sum of multiplicity at least three. Here are the short details. Each vertex degree in a centerless family is at most three by comparing to one edge avoiding that vertex. With degree three at $a$, every edge missing $a$ must choose one endpoint of each of the three disjoint spoke pairs of sum $s$. Two different transversals would agree on exactly one position and flip the other two. Equal transversal sums would give $2(u+v)=2s$ at the flipped endpoints $u,v$, making them partners in the same pair, a contradiction. If all degrees are at most two the family has at most four edges since each edge meets at most three others. Four such edges would have six distinct pairwise intersections $x_{ij}$ filling all incidences. Adding edges 1 and 2 and subtracting edges 3 and 4 yields $2x_{12}=2x_{34}$, impossible. By (2) the number of possible four-edge centerless sum values is at most $n\#\{s:r(s)\ge3\}\le3n^2/2$.

## The exact form of a centerless three-edge family

The three intersection points are distinct, say $a,b,c$. The edges have the form
\[
                 \{a,b,c+h\},\quad\{a,c,b+h\},\quad\{b,c,a+h\}
\]
for a common nonzero $h$: subtract $a+b+c$ from their common sum. All six displayed vertices $a,b,c,a+h,b+h,c+h$ are distinct, by linear intersection of the three edges. Thus each such sum uses three vertex-disjoint pairs of a single unsigned difference $\{h,-h\}$.

Choose one orientation $h$ of each unsigned nonzero difference and write $e(h)$ for the number of edges $x\to x+h$ in $A$. Each unordered pair occurs in exactly one unsigned class. Three chosen edges in one class can give at most two centerless-three sum values, according to whether the one-shift or two-shift triples are used. For $e(h)<16$, the total number of such sum values is at most
\[
       2\sum_{e(h)<16}\binom{e(h)}3
       \le (182/3)\binom n2\le(91/3)n^2.                      \tag{3}
\]

## Rich differences and their singleton sums

Suppose $e(h)\ge16$. The value $2h$ cannot be any old difference. Otherwise take an old pair $c,c+2h$. Every vertex belongs to at most two directed $h$-edges, so one can choose two $h$-edges $a\to a+h$ and $b\to b+h$ disjoint from the old pair and from one another, successively excluding at most eight edges. Now
\[
                   (a+h)+(b+h)+c=a+b+(c+2h)
\]
has six distinct entries. In particular all the $h$-edges are a matching: two incident edges of the same unsigned class would form an $h$-path of length two, since $h\ne-h$.

The endpoint supports of any two different rich unsigned difference classes are disjoint. A common endpoint $x$ with respective other endpoints $b,c$ has $b\ne c$. Choose an edge $h_2\to h_1$ with signed difference $b-x$, avoiding $b,c$, and an edge $k_2\to k_1$ with signed difference $c-x$ avoiding $b,c,h_1,h_2$. The matchings have enough edges in either orientation. Then $h_1+k_2+c=h_2+k_1+b$ contradicts the hypothesis.

For a fixed rich oriented $h$, write its edges $u_i\to u_i+h$. **Every pair $u_i+u_j$ for $i\ne j$ has a unique representation by two distinct elements of all of $A$.** If $p+q=u_i+u_j$ is different, it avoids $u_i,u_j$ by cancellation. It cannot contain both $u_i+h$ and $u_j+h$, since that would imply $2h=0$. Choose, for instance, $u_i+h\notin\{p,q\}$, interchanging $i,j$ if necessary. Pick an unused $h$-edge $c\to c+h$ disjoint from $p,q$ and from the two original edges. The equation
\[
                     p+q+(c+h)=(u_i+h)+u_j+c
\]
uses six distinct elements. The same uniqueness holds for pairs among the high endpoints by reversing $h$.

Take three different $h$-edges. Their all-low triple sum is **globally singleton** among the restricted triple sums: any other representation must share a vertex with it, and cancellation would contradict the uniqueness just proved for the other pair. Their all-high sum is singleton for the same reason. These two singleton sums are distinct, as are all such singleton sums associated with different edge triples of rich classes: different edge triples give different actual three-element sets, low and high vertex pools are disjoint, and distinct rich classes have disjoint endpoint supports.

A centerless threefold sum produced by a rich class uses three of its edges and has one of their two middle sum values. Consequently the number of these threefold values is at most the total number of the two singleton values just associated to each rich edge triple. Each contributes $+1$ to multiplicity minus two; each distinct associated singleton contributes $-1$. The entire rich threefold contribution can therefore be canceled in the total excess.

## Combining counts and sharpness

Let $m_t$ be the number of three-element subsets of sum $t$. In $\sum_{t\in S}(m_t-2)$, the centered families of size at least three contribute at most $9n^2/2$. The centerless four-edge families contribute at most $2(3n^2/2)=3n^2$. The small-difference centerless three-edge families cost at most $(91/3)n^2$ by (3), while the rich class families are compensated by distinct singleton losses. Size two contributes zero. The total is at most $(227/6)n^2<38n^2$, giving (1).

For the interval bound use $|S|\le3N$ and deduce $n^3-231n^2+2n\le36N$. For $n\ge231$ this implies $(n-231)^3\le36N$. For odd finite groups substitute $Q$ in place of $3N$.

To see that the leading support coefficient $2$ is sharp, take
\[
                  A_m=\{7\cdot10^i,\ 7\cdot10^i+1:0\le i<m\}.
\]
An equality of triple sums identifies both the underlying multiset of powers of ten and the number of upper-sheet choices. For six distinct integers a repeated underlying power is impossible, because its two copies would both be needed on each side. With three different powers the two triples must instead use complementary choices in each fiber, making the two upper-sheet counts add to three and hence unequal. So $A_m$ is weak $B_3^*$. Three distinct fibers give four different sum values, and a repeated fiber plus another gives two, with no overlap among the underlying multisets. Therefore $|S|=4\binom m3+2m(m-1)$ and $\binom{2m}3/|S|\to2$.
