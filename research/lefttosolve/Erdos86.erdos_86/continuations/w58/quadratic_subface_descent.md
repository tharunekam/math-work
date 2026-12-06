# Sharp tradeoff between retained dimension and vacancy for quadratic rows

Let \(H_n\subseteq Q_n\) be square-free, with each directional presence indicator a multilinear polynomial of degree at most two over \(\mathbb F_2\), and suppose its edge density tends to \(1/2\). For every fixed \(0<\theta\le1\) there is an actual coordinate face \(F_n\) of dimension \(\lfloor\theta n\rfloor\) with
\[
 p(F_n)\to\tfrac12,\qquad
 v(F_n)\le \frac{(2\theta-1)_+}{\theta^2}\,v(H_n)+o(1).               \tag{1}
\]
In particular one can keep half the coordinates and make the vacancy tend to zero. The coefficient in (1) is sharp as a uniform bound over this class, even if the outside assignment is chosen after selecting the coordinates. The existing half-density theorem for quadratic rows by itself gives no such guarantee for the faces of an individual graph.

## Two sets of directions

Write \(p_i\) for the mean of row \(f_i\) and \(V_{ij}\) for the \(ij\)-square vacancy. We use two statements from [the quadratic vacancy bound](quadratic_vacancy_bound.md). First, the number of directions having \(p_i>1/2+\epsilon\) is bounded independently of dimension for fixed \(\epsilon>0\), so \(\mathbb E_i|p_i-1/2|\to0\). Discard \(o(n)\) exceptional axes to obtain uniform closeness. Second, for a square-free cube and a family of nearly balanced directions having at most a fixed number of distinct unit translates per row, the average \(V_{ij}\) within that family tends to zero as its size grows. Directions outside the family are unrestricted.

For a quadratic Boolean polynomial of polar rank \(r\), there are at most \(2^{r+1}\) translates. Its sign has correlation at most \(2^{-r/2}\) with any affine sign, by averaging a first difference over two uniform inputs. In every pair, square-freeness and cancellation across the two axis bits give
\[
 4V_{ij}=2-2p_i-2p_j+
  \mathbb E(-1)^{f_i+\partial_i f_j}+
  \mathbb E(-1)^{f_j+\partial_j f_i}.
\]
Thus two good rows of rank at least \(R\) have \(V_{ij}\le\max_{k\ {\rm good}}|p_k-1/2|+2^{-R/2}/2\). For each fixed \(R\), the degree-normalized total vacancy within the good rows of rank below \(R\) tends to zero by the bounded-translates statement (if this set stays small its normalized contribution is already negligible). Choose \(R_n\to\infty\) slowly enough to preserve that conclusion. The good axes of rank at least \(R_n\) then also have negligible internal vacancy. Put the discarded \(o(n)\) axes in either set. We have partitioned all axes into \(A,B\) with
\[
 \sum_{\{i,j\}\subseteq A}V_{ij}+
 \sum_{\{i,j\}\subseteq B}V_{ij}=o(n^2).                              \tag{2}
\]

Take \(A\) to be the larger set, write \(a=|A|/n\ge1/2\), and put \(k=\lfloor\theta n\rfloor\). If \(|A|\ge k\), choose a uniform \(k\)-subset of \(A\). Its expected pair vacancy tends to zero by (2). If \(|A|<k\), keep the entire set \(A\) and a uniform \((k-|A|)\)-subset of \(B\). Each cross pair survives with probability \((k-|A|)/(n-|A|)\). Consequently its expected pair vacancy is at most
\[
 \frac{n(n-1)}{k(k-1)}\frac{k-|A|}{n-|A|}\,v(H_n)+o(1).
\]
At fixed \(k<n\), the middle ratio decreases as \(|A|\) increases. Substituting \(n/2\) gives (1), including odd \(n\) by rounding. For \(k=n\) the statement is immediate.

Fix the remaining bits uniformly. This preserves the expected pair vacancy. The expected edge density tends to \(1/2\), as every chosen set has \(\Theta(n)\) axes and the original mean absolute directional bias vanishes. Every restriction remains quadratic and square-free. In growing dimensions the supremum of densities in this class is at most \(1/2+o(1)\) by the finite high-row theorem. Thus the realized densities converge to \(1/2\) in mean absolute deviation. Condition on densities at least \(1/2-o(1)\) using a sufficiently slowly decreasing tolerance and take an outcome of vacancy no greater than the conditional mean.

## Sharpness under arbitrary coordinate restrictions

Use the [paired quadratic construction](quadratic_vacancy_equality.md) in \(n=4t\) dimensions. There are two sets \(X,Y\) of \(2t\) directions. Pair the directions in \(X\), write \(u_h\) for the parity of pair \(h\), and assign \(b_i=0,1\) to its two members. Define
\[
 Q=\sum_{h<k}u_hu_k+\sum_{i\in X}b_i x_i,\qquad
 f_i=\partial_iQ\quad(i\in X),\qquad
 f_j=Q+\sum_{k\in Y\setminus\{j\}}x_k\quad(j\in Y).
\]
All global row means are \(1/2\). Two directions of \(X\) either have complementary rows on one pair or flip across each other. Two directions of \(Y\) flip across each other. Thus there are no vacancies within either set. On a mixed \(i,j\) square the \(i\)-edges agree. If they are present then the \(j\)-edges differ, since \(\partial_i f_j=f_i\), proving square-freeness. If they are absent, the \(j\)-edges agree.

These facts persist with arbitrary outside bits fixed. On a restriction retaining \(x\ge3\) axes of \(X\) and \(y\ge2\) of \(Y\), every chosen \(i\)-row varies with an \(X\) bit outside its own pair, hence is balanced. Each chosen \(j\)-row is balanced from another free \(Y\) bit. When the \(i\)-row is absent, the remaining free \(Y\)-bit makes the common \(j\)-bit absent with probability \(1/2\). Thus the unconditional vacancy of each mixed directional pair is \(1/4\). The vacancy on the restriction is \(xy/[2k(k-1)]\), \(k=x+y\), while the whole cube has \(v(H_n)=n/[8(n-1)]\).

For \(k/n\to\theta>1/2\), both \(x,y\ge k-n/2\) grow. The product \(xy\) is minimized by using all \(n/2\) coordinates of one set. Therefore every such face has vacancy at least \(v(H_n)(n-1)(2k-n)/[k(k-1)]\), and equality is attained. At \(\theta\le1/2\) a one-set restriction has zero vacancy and, in growing dimension, can be chosen balanced. This proves sharpness of the entire uniform tradeoff.

The unrestricted argument in [Marked vacancy descent](marked_vacancy_descent.md) applies to all square-free graphs but uses a measured fluctuation and can produce much smaller face dimensions. The linear dimension guarantee here uses the degree-two row hypothesis.

## Coordinated isometric copies

The direction partition (2) yields three permutations of every graph in the near-half quadratic class whose common empty-square fraction tends to zero. Write \(b\le n/2\) for the smaller set size. Assign each coordinate a three-bit word. When \(b\) is even, use \(b/2\) occurrences of each of \(100,010,001\), and use \(111\) elsewhere. When \(b\) is odd, use \((b-1)/2\) occurrences of each of the three singleton words, one \(000\), and \(111\) elsewhere. Each bit position has exactly \(b\) zeros, so it specifies an axis permutation sending the smaller set to those zeros. Any pair of nonexceptional words agrees in some position, since the four odd-parity words contain no complementary pair. The common vacancies over such pairs are therefore bounded by the sum of the three within-set vacancy masses in (2). The possible exceptional coordinate affects at most \(2/n\) of the directional pairs. This gives coverage by the union of three copies. The following stronger trade certifies square-free outputs and preserves multiplicities.

### A finite two-copy exchange

Let \(H\) be any square-free cube graph, let \(a\) be a translation, and let \(Y\) be any set of rows satisfying \(f_i(x+a)=1-f_i(x)\) identically. In the two parents \(H,H+a\), every physical edge in a direction of \(Y\) has multiplicity one. In their two children give these rows to the full transverse parity \(P_i(x)=\sum_{j\ne i}x_j\bmod 2\) and its complement, respectively. Every other row stays with its own parent. The total multiplicity of every physical edge is preserved. Each child has exactly the original edge count in each direction since the replaced rows are balanced. Every face meeting \(Y\) has exactly one of the two parallel sides in a chosen \(Y\)-direction. Both children are square-free and these faces are covered. For directions \(i,j\notin Y\) the two child vacancy fractions equal the original \(V_{ij}\), by translation invariance of the count. In particular both children have the same vacancy.

For a quadratic graph put \(b_i=|2p_i-1|,\ B=n^{-1}\sum_i b_i\). Let \(q_i\) be the fraction of translations that complement row \(i\) identically, and let \(r_i\) be the rank of its polar form. Then
\[
 2^{-r_i/2}=b_i+\sqrt{2q_i}.
\]
Indeed, translations in the radical of the polar form, of relative size \(2^{-r_i}\), give constant first differences. Their signs form a character on that radical. The square of the mean row sign is the mean sign of a uniform first difference. Translations outside the radical contribute zero to this mean. A trivial radical character gives \(b_i=2^{-r_i/2},q_i=0\). A nontrivial one gives \(b_i=0,q_i=2^{-r_i-1}\). For every affine twist the same polar rank gives absolute bias at most \(2^{-r_i/2}\).

For \(i\ne j\) the signed pair identity above now gives
\[
 4V_{ij}\le 2(b_i+b_j)+\sqrt{2q_i}+\sqrt{2q_j},\qquad
 \max(q_i,q_j)\ge 2\left(V_{ij}-\frac{b_i+b_j}{2}\right)_+^2.       \tag{3}
\]
Select a uniform translation \(a\) and exchange all its complemented rows. The expected vacancy removed on this directional pair is at least \(V_{ij}\max(q_i,q_j)\). The right side of (3) times \(V_{ij}\) is at least twice the cube of the positive part in (3). Averaging and applying Jensen proves that a single translation yields two children, each satisfying
\[
 v_{\rm child}\ \le\ v-2(v-B)_+^3.                                    \tag{4}
\]
Both remain quadratic. Their directional biases are unchanged, so the same \(B\) works at every iteration. For \(t\ge1\), following either chosen child at each step gives \(v_t\le B+1/(2\sqrt t)\). In fact for \(x_t=(v_t-B)_+>0\) the inequality \(x_{t+1}\le x_t(1-2x_t^2)\), as long as the next excess is positive, implies \(x_{t+1}^{-2}\ge x_t^{-2}+4\). Near density one half in this square-free quadratic class, \(B\to0\). The trades then reduce vacancy to zero in the limit on the original cube dimension, with exact directional counts. The simultaneous packing of many translates of the original graph is developed in [the complementary exchange analysis](forced_parallel_exchange.md).

### One unit translation at maximum quadratic vacancy

Assume now \(p\to1/2,\ v\to1/8\). Write \(A\) for the nonconstant affine rows. The [quadratic equality structure](quadratic_vacancy_equality.md) proves \(|A|\sim n/2\), shows that pairs entirely outside \(A\) contribute \(o(1)\) to vacancy, and gives a row \(j\notin A\) for which
\[
 A_j=\{i\in A:\partial_i f_j=f_i\}
\]
misses only \(o(n)\) members of \(A\). On \(A_j\) the polar matrix of \(f_j\) is the adjacency matrix of a complete graph with a matching removed. Indeed its \(ik\) entry is \(\partial_k f_i=\partial_i f_k\); a zero for two distinct axes makes their balanced rows complements by square-freeness. Two different affine rows cannot be identical, so each has at most one complement.

Fix any \(k\in A_j\). The unit translation \(e_k\) complements all rows of \(A_j\) except \(k\) and at most its matched partner. Trade those complemented rows as above. The remaining vacancy either belongs to a pair outside \(A\) or meets one of \(o(n)\) exceptional affine axes. Thus both children have \(v=o(1)\) after this single unit shift and still have the exact original directional counts.

The explicit sharp example above has an exact two-copy solution without exceptions. Translation by the sum of all \(Y\) coordinates complements all \(Y\)-rows, since \(|Y|-1\) is odd. The sum of the two coordinate vectors of any single \(X\)-pair also complements all \(Y\)-rows, since it preserves every \(u_h\) and flips the linear term of \(Q\). Either translation therefore produces two children with no empty square at all. The within-\(X\) faces were already covered. These starting examples have density \(1/2\) and vacancy tending to \(1/8\).

The replay checks both exact exchanges and their physical edge multiplicities in \(Q_8,Q_{12}\), the three-permutation layouts through dimension 100, and all two-copy candidates for all 2,902 square-free graphs in \(Q_3\), where every directional row is quadratic.

### A sharp rank bound on every empty square

There is also a pointwise obstruction. Every empty square of a square-free quadratic graph uses at least one row of polar rank at most **eight**. If both marked rows are balanced, at least one has rank at most **six**. Both constants are attained.

In the full cube take the affine slice \(L=\{\partial_j f_i=\partial_i f_j=0\}\). It contains the empty square and has codimension at most two. On it the two restricted functions \(f,g\) never both equal one, since their two parallel sides then agree. They have a common zero, so \(f+g\) is not the constant one. Every nonconstant quadratic on an affine space has signed bias at least \(-1/2\), by the radical formula above (a nonaffine polar rank is even and at least two). With uniform expectation on \(L\), disjoint support gives
\[
 \mathbb E(-1)^f+\mathbb E(-1)^g=1+\mathbb E(-1)^{f+g}\ge1/2.
\]
One restriction has positive bias at least \(1/4\), hence rank at most four. Restoring each missing vector-space dimension raises the rank of a bilinear form by at most two. This gives eight. If the chosen original row is balanced, it has a radical vector \(t\) that complements it. Such \(t\) lies outside the direction space of \(L\), since the restriction has nonzero bias. Enlarge that direction space by \(t\) first, which adds zero polar rank, then restore at most one further dimension. The balanced bound is six.

For sharp examples let \(F=x_1x_3+x_2x_4,\ G=F+x_1+x_2+x_1x_2\) in four variables. These disjoint functions have a common zero and each has rank four. Use independent coordinates \(u,v\) and two distinct marked directions \(i,j\). On \(Q_8\) choose
\[
 f_i=F+u x_j+v,\qquad f_j=G+v x_i+u.
\]
Both are balanced of rank six. When \(u=v=0\) the two functions are disjoint. Otherwise some marked row changes on the opposite side. The marked square at the origin is empty. In \(Q_{10}\), replace the last summands \(v,u\) by \(vs,ut\) with independent auxiliary coordinates \(s,t\). Both ranks are now eight and the empty square persists. In each example set every other row to full transverse parity. This makes every other direction pair square-free.

Consequently a balanced row of rank at most six, with antiperiod fraction at least \(1/128\), meets every empty square except possibly those incident to an unbalanced row of rank at most eight. There are at most \(16nB\) such exceptional directions by their absolute bias of at least \(1/16\). Thus the exchange in (4) also has a choice removing at least \((v-32B)_+/128\). These two bounds can be optimized separately over the translation; selecting a translation with maximum vacancy removal attains both. The same pointwise rank obstruction strengthens the simultaneous packing described in [the many-copy exchange](forced_parallel_exchange.md).

## Every ordinary saturation of the paired seed has an exact two-copy exchange

For the paired quadratic example in \(n=4t\) dimensions above, take \(t\ge2\). **Every** square-free supergraph obtained by adding edges to that seed still admits the two-copy exchange that covers every square and preserves each child's directional counts. In particular this holds after any ordinary saturation. Uniformly over all such completions, their densities approach \(1/2\) and their vacancies approach \(1/8\). Thus the minimum number of copies is exactly two for all sufficiently large members of this class.

Indeed each \(X\)-pair has complementary rows, so at every vertex exactly \(t\) directions in \(X\) are present. If a \(Y\)-edge in direction \(j\) is absent, take any present \(X\)-direction \(i\) at that vertex. Both \(i\)-edges on the \(ij\)-square are present since the \(X\)-rows ignore the \(Y\)-bits. The far \(j\)-edge is present since \(\partial_i f_j=f_i=1\) there. These three edges constitute a detour, so no square-free supergraph can add that \(Y\)-edge.

Two distinct missing \(X\)-edges at the same vertex must be in different paired groups. Their rows both change across the other's axis by the formula for \(\partial_iQ\). Both opposite sides of their common square are therefore already present in the original graph. Consequently all additions, in any square-free supergraph, form a matching of \(X\)-edges. Their number is at most \(2^{n-1}\). Writing \(p',v'\) for its density and vacancy, incidence counting gives the uniform bounds
\[
 \tfrac12\le p'\le\tfrac12+1/n,\qquad
 v(H)-4/n\le v'\le v(H),\qquad v(H)=\frac{n}{8(n-1)}.
\]
The vacancy bound uses the fact that every inserted edge belongs to \(n-1\) squares. The pure \(X\)-squares were all covered before any additions and remain covered.

Let \(h\) flip all \(2t\) coordinates of \(Y\). In direction \(j\in Y\) exactly \(2t-1\) of the inputs in the parity term of \(f_j\) change, while \(Q\) is unchanged. Thus this one fixed \(h\) complements all the unchanged \(Y\)-rows in every completion \(H'\). Take \(H'\) and \(H'+h\). Leave each parent's \(X\)-rows with that parent. Replace its \(Y\)-rows by full transverse parity in the first child and complementary transverse parity in the second. Every physical \(Y\)-edge has multiplicity one before and after; every \(X\)-edge retains its original multiplicity as well. The replaced rows are all balanced, so each child has the exact same edge count in **every** direction as \(H'\). On any face involving \(Y\), a marked \(Y\)-row has exactly one of its two opposite sides present. A pure \(X\)-face stays covered and square-free. Both children are therefore covered and square-free, while a single input copy with \(v'>0\) cannot be reassigned into a covered child. This argument imposes no invariance assumption on the added matching.

The companion `saturated_paired_exchange.js` constructs two ordinary greedy saturations apiece in dimensions 8, 12 and 16. It inspects all host edges and all squares of every saturated graph and of both children, checks the matching condition, independently finds a detour for every missing saturated edge, and verifies every physical multiplicity and every individual directional count. In dimension 16 its two orders leave 131,728 and 131,720 empty squares, respectively, and each two-copy exchange gives zero empty squares in both children. No choice of a maximal extension is required in the analytic proof.


## Exact half density and ordinary saturation in the paired construction

There are ordinarily saturated square-free cube graphs with exactly half of every direction retained and every limiting vacancy in [0,1/8]. Two translated copies can be reassigned into two covered square-free graphs, each preserving every directional edge count, and together preserving multiplicity at every physical edge. Every positive limiting vacancy requires at least two copies for all sufficiently large dimensions of the constructed sequence.

On a cube with |X|=2a, |Y|=2b, a≥4, b≥1, pair the X axes in order. Write u_h=x_{2h}+x_{2h+1} and Q=Σ_{h<k}u_hu_k+Σ_h x_{2h+1} over F₂. The first three pairs of X are guards. On the remaining X axes i use f_i=D_i Q, and on Y use f_j=Q+Σ_{k∈Y\\{j}}x_k. A guard axis in pair h<3 has row u_{(h+1) mod 3}+(i mod 2)+Σ_{k∈Y} x_k. A row equal to one retains the edge, and each row ignores its own bit. Every row is balanced. The two rows in each X pair have complementary values, including every guard pair.

At fixed Y parity the six guards form a graph K or its complement. A guard pair spans squares with two parallel edges. Between distinct guard pairs exactly one row flips across the other axis. In either sign of K, each missing guard edge has a three-edge detour along the retained axis of its successor pair. The retained successor row is constant across the original axis. Every guard–unguarded X square has exactly one of its two unguarded X edges, as D_iD_g Q=1 for different pairs. Every guard–Y square has exactly one guard edge, and every Y–Y square has one edge in each direction. An unguarded pure-X square within a pair has two parallel edges. Between different unguarded pairs both rows flip, giving two edges. In unguarded X–Y squares the X row is constant across Y and D_i f_j=f_i. Thus retained X rows give three-edge squares. With f_i=0 the Y rows agree, and their common value is a fair bit conditional on f_i, using any other Y bit. These squares are empty with probability 1/4 and have two edges otherwise. For n=2a+2b this gives the exact vacancy

    v = (2a−6)(2b)/(2n(n−1)).

Each missing unguarded X edge has a detour along any of the three present guards, because that guard remains present across the unguarded direction and D_g f_i=1. Each missing Y edge has a detour along a retained unguarded X direction, which exists in each unguarded pair, because D_i f_j=f_i. This establishes ordinary saturation.

Translate by all Y bits. Because 2b−1 is odd, every Y row is complemented. In each child retain the non-Y rows of the corresponding parent. For the Y rows use full transverse parity in one child and its complement in the other. Every square involving Y now has exactly one of the opposite edges in at least one direction. All squares on the remaining coordinates were already covered and square-free. Each Y edge has total multiplicity one before and after, and every directional count is preserved in each child.

For an odd-dimensional cube add a coordinate s. Copy the old rows unchanged on its two layers and take f_s to be the parity of all old coordinates. Each new square has exactly one s edge. At every missing s edge there is a present old direction, and it supplies a detour. The exchange above still works, including squares using s. With n=2a+2b+1 the displayed vacancy formula holds with this new n. Choosing the proportion of X coordinates to tend to λ gives v→λ(1−λ)/2, which traverses [0,1/8]. The construction uses quadratic rows and the established quadratic limiting upper bound at half density is 1/8.

The executable checks K and its complement on all 64 vertices and 240 squares, then verifies full physical multiplicities, all missing-edge detours, distinct row counts and all parent/child squares in the guarded Q10, Q11, Q12, Q16 and Q17 examples. It preserves the earlier saturation tests for the original paired seed.
