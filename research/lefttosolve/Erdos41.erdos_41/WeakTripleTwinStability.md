# Inverse formula for restricted triple-sum support of weak sets

Let $A$, $n$ and $S$ be as in [SharpWeakRestrictedTripleSupport.md](SharpWeakRestrictedTripleSupport.md): the ambient abelian group has injective doubling, and $A$ has no equality of six distinct old entries. Choose one orientation of each unsigned difference $\{h,-h\}$. For every rich direction, meaning at least 16 pairs $u,u+h$ in $A$, let $m_h$ be the number of such pairs. The rich twin edges form disjoint pairs, including disjointness of the vertex pools for different rich directions. Then
\[
 0\le
 \binom n3-|S|-
 \sum_{h\ {\rm rich}}\left[\binom{m_h}{2}(n-2m_h)+4\binom{m_h}{3}\right]
 \le \tfrac{59}{2}n^2 .                                          \tag{1}
\]
Consequently if $p_h=2m_h/n$,
\[
 \frac{|S|}{\binom n3}
   =1-\frac14\sum_{h\ {\rm rich}}(3p_h^2-p_h^3)+O(1/n).         \tag{2}
\]
The error is absolute as $n\to\infty$. Near equality in the sharp support factor $2$ forces one common translation $h$ whose disjoint twins cover nearly the entire set. More explicitly, if the ratio on the left of (2) is at most $1/2+\varepsilon$, there is a class with $2m_h\ge(1-4\varepsilon)n-O(1)$ whenever the right-hand bound is positive and $n$ is sufficiently large for the ratio to force a rich class. Conversely coverage of $n-o(n)$ vertices by one rich class gives ratio $1/2+o(1)$. If the largest rich class has $o(n)$ vertices, the restricted triple-sum ratio tends to one.

## The canonical equivalence relation

Each rich $h$ supplies disjoint fibers $\{u_i,u_i+h\}$, also distinct across different $h$ by the companion note. Treat every unmatched vertex as a singleton fiber. For an unordered triple of distinct actual elements, record the multiset of its fiber identifiers and, separately for each rich direction, the number of its three entries chosen at the high endpoint. Equality of these records implies equality of the actual integer or group sums, since each high endpoint adds exactly its direction to the sum of the underlying selected low endpoints.

The number of triple representations minus the number of different records is exactly the sum in (1). For two different $h$ fibers and one outside vertex, the four low/high configurations make three records, losing one for each of $\binom{m_h}{2}(n-2m_h)$ choices. Three different $h$ fibers give eight configurations and four records, losing four. A triple that includes both members of the same fiber has those two choices fixed and gives no loss. With at most one chosen fiber from every direction there is no loss either. This proves the left inequality of (1).

## Noncanonical pair exchanges

Two different three-element subsets with equal sum must share exactly one vertex, so their comparison reduces to an exchange of distinct pairs with the same sum. If that pair sum has at least three representations, all triples containing one of its pairs together number at most
\[
                  n\sum_{s:r(s)\ge3}r(s)\le 9n^2/2
\]
by the nine-class vertex incidence bound in the companion note.

A pair sum with exactly two representations gives a four-element parallelogram support $F$. In a group with injective doubling a fixed support has at most one such partition; two different equal-sum pairings on it would give $2x=2y$ for two different vertices. Two distinct parallelogram supports **cannot intersect in exactly one vertex**. If their common vertex is $x$, write the two equalities as $a+b=c+x$ and $p+q=r+x$; then $a+b+r=p+q+c$ has six distinct entries.

For fixed different vertices $x,y$ the number of these two-representation supports containing both is at most $1+e(y-x)$, where $e$ counts pairs of the corresponding unsigned difference. If $x,y$ occur on the same side, their pair has at most one alternate representation. If they occur across the two sides, the remaining two entries are determined by an ordered pair of signed difference $y-x$. If a support $F$ contains no pair of a rich difference, then every vertex $x\in F$ lies in at most 48 two-representation supports altogether: each other support through $x$ must meet at least one of the three other vertices of $F$, with codegree at most $1+15=16$. Summing degrees over vertices of degree at most 48 shows that at most $12n$ supports have no rich pair.

If a support has a rich pair **across** its equal-sum sides, its other two vertices form an edge of the identical signed difference with the opposite choice of high member. Exchanging these representation pairs preserves the canonical record. The remaining supports with a rich pair have one on the same side; each such rich matching edge, when its sum has multiplicity exactly two, gives at most one alternative support. There are at most $n/2$ rich edges in all. Consequently at most $(25/2)n$ two-representation supports can give a noncanonical exchange. The number of triples containing one of their two equal-sum pairs is at most $25n^2$.

In total at most $(59/2)n^2$ triples can participate in an exchange between different canonical records. Choose one representative triple per record. At a sum with multiple records every such representative participates in a noncanonical exchange, so the number of records minus the number of actual sums is bounded by this exceptional triple count. This proves (1).

## Stability calculation

Expand the contribution of one direction as $nm_h^2/2-m_h^3/3$ with lower-order terms $-nm_h/2-m_h^2+4m_h/3$. Their total is $O(n^2)$ since $\sum_h m_h\le n/2$. Division by $\binom n3$ gives (2). Write $p=\max_h p_h$ (zero for no rich directions). Since $\sum p_h\le1$ and $x(3-x)$ is increasing on $[0,1]$,
\[
                 \sum_h(3p_h^2-p_h^3)\le p(3-p).
\]
Thus a ratio at most $1/2+\varepsilon$ implies $(1-p)(2-p)\le4\varepsilon+O(1/n)$, yielding the stated coverage. The converse follows directly from (2).
