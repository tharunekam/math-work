# Admissible cube partitions with one literal in each coordinate block

Partition the active physical axes into \(r\) blocks. Suppose every tile fixes exactly one physical coordinate in each block. The graph consisting of the edges between tiles is admissible when distinct tiles have a number of opposite fixed literals different from two. There is one tile for each sign word \(v\in\{0,1\}^r\): set every physical bit in block \(i\) to \(v_i\) and examine the unique tile containing this input. The location \(L_i(v)\) of tile \(v\)'s literal in block \(i\) is independent of \(v_i\); disjointness of the tiles at \(v\) and \(v+e_i\) forces their \(i\) locations to agree. Conversely, for any such location maps the tiles partition the cube if each distinct pair has at least one opposed literal. Each occupies \(2^{-r}\) of the cube, so disjointness gives coverage.

### Two choices per block

If every block has at most two active physical coordinates, then \(r\le4\). This bound is sharp: there is a four-regular, eight-axis example. In an arbitrary one-literal-per-block admissible partition there are at most four blocks with at most two active coordinates. To apply the first claim, freeze the sign words outside any proposed five such blocks. Locations in common-sign blocks cannot create opposed literals. The induced location scheme on the five remaining blocks inherits both disjointness and exclusion of separation two.

Label the two locations by zero and one, allowing a constant location for a singleton block. Write \(D_j f(v)=f(v)+f(v+e_j)\) over the binary field. Two sign changes in blocks \(i,j\) must produce exactly one opposed literal. Hence \(D_j L_i+D_i L_j=1\) for every distinct pair. Choose a linear prefix system \(P_i\) with this curl, for instance \(P_i=\sum_{j<i}v_j\). Then \(L_i=P_i+D_i\phi\) for a common Boolean polynomial \(\phi\): the zero-curl difference can be summed from the origin along a cube path, since cancelling a doubled step or commuting consecutive distinct steps preserves the sum.

For any three changed bits \(i,j,k\), the number of opposed literals is one or three. Thus the sum of the three changes in location is zero modulo two. The contribution of the prefix system is one, as each of three pairs contributes once. With \(S=\{i,j,k\}\), the remaining contribution is
\[
  \Bigl(\sum_{\ell\in S}D_\ell\Bigr)
  \Bigl(1+\prod_{\ell\in S}(1+D_\ell)\Bigr)\phi
  =D_iD_jD_k\phi.
\]
The derivatives commute and have square zero. Therefore each third derivative equals one at every vertex. The multilinear expansion of \(\phi\) has all cubic coefficients one and no terms of higher degree. Independent exchanges of the two location labels in each block absorb constants in \(L_i\). Precisely the remaining candidates are
\[
 L_i(v)=\sum_{j\ne i}a_{ij}v_j+
 \sum_{\substack{j<k\\j,k\ne i}}v_jv_k,\qquad a_{ij}+a_{ji}=1.
\]
For fewer than three variables the same formula applies with empty sums.

For a set \(S\) of four changed signs, the change in \(L_i\), \(i\in S\), equals
\[
 1+\sum_{j\in S\setminus\{i\}} a_{ij}+\sum_{j\notin S}v_j.
\]
The four induced tournament outdegrees sum to six. Hence the number of opposed locations is even, and toggling any outside bit complements this number to four. For \(r\ge5\) it is impossible for both numbers to avoid zero and two. At \(r=4\) admissibility instead requires the outdegrees all to be odd. The tournament then has one vertex of outdegree three and the other three form a directed cycle. These eight labelled tournaments all give valid partitions: the one-, two- and three-change conditions hold and the four-change case gives four opposed literals. With location labels normalized at the zero word, the exact counts for \(r=1,2,3,4\) are \(1,2,8,8\). The companion replay also checks the normal form starting from arbitrary Boolean truth tables through four blocks.

### Unilateral dependencies

Suppose for each pair \(i,j\), at least one of \(L_i,L_j\) ignores the other sign coordinate everywhere, with arbitrary finite location alphabets. Then the partition is the complete binary decision tree on distinct physical coordinates, up to permutation and relabelling. In particular it has exactly \(2^r-1\) active axes. This applies whenever all location maps are affine over binary vector spaces, since in that case each change indicator is constant in the context and the condition on two changed signs forces exactly one dependence.

In detail, for each pair orient an arrow \(i\to j\) when \(L_i\) responds to \(v_j\). With the other side independent, admissibility on the two-change pair requires such a response at every vertex, so the arrows form a tournament. A directed triangle would give a three-sign change where every affected location changes: each of the three rows ignores one changed sign, responds to the other and ignores its own. The two tiles would intersect. The tournament is therefore transitive, and its order may be chosen so that \(L_i\) depends only on later signs. If two distinct suffix words had the same \(i\) location, first compare the two complete words using just their differing suffix signs, then add a change in sign \(i\). All later rows retain their previous comparisons; the extra change adds exactly one opposed literal. In fact all such suffix comparisons have exactly one opposed literal, by induction on the size of the changed set: removing its earliest member leaves every later comparison unchanged, so the count increases by at most one, starting at one, and can never take the value two. This proves injection of the suffix words at every row. Each possible suffix selects exactly one physical coordinate, producing the claimed binary tree and count.

Without a global unilateral condition, form the graph on logical blocks joining pairs in which both location maps depend on the other sign somewhere. Every independent set of \(s\) blocks induces, after freezing the remaining signs, the same unilateral scheme on those \(s\) blocks. Thus its independence number is at most \(\log_2(n+1)\) for \(n\) active physical coordinates. In particular the number of mutually dependent block pairs is at least \(\tfrac12r(r/\log_2(n+1)-1)\), by the elementary independence lower bound \(r^2/(r+2|E|)\).

These results concern partitions admitting the specified global division of their axes into blocks. They neither classify arbitrary admissible partitions nor bound the unrestricted square-free extremal density.
