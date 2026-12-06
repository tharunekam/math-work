# Forced parallel links in exchanges with a relabelled cube graph

Let $H\subseteq Q_n$ be square-free, $n\ge2$, and let $J$ be a uniform cube-isometric image of $H$. Write $p$ for the edge density of $H$ and $f_3$ for the fraction of its geometric squares having three retained edges. In the selected-witness exchange construction, each full square of $H\cup J$ contributes a chosen pair with one edge from $A=H\setminus J$ and one from $B=J\setminus H$. The bounds below hold simultaneously for every choice of these pairs.

If $H$ and $J$ each occupy three edges of a square and their two missing edges are parallel and distinct, these two edges are the unique possible exchange pair in that square. Add just those compulsory parallel links, on vertex set $D=A\cup B$. Write $C(e)$ for the resulting component of $e\in D$. Each component uses only one cube direction and is contained in the corresponding component of every selected-witness graph.

For a uniform host edge $e$, independently of $J$,
$$
 \mathbb E\big[\mathbf1_{\{e\in D\}}\log_2|C(e)|\big]
       \ \ge\ \frac{n-1}{8}\, f_3^2 .                              \tag{1}
$$
In particular, if $0<p<1$, put $h=f_3^2/[16p(1-p)]$. For every $0\le a<h$,
$$
 \Pr\big(|C(e)|\ge 2^{a(n-1)}\mid e\in D\big)
       \ \ge\ \frac{h-a}{1-a}.                                    \tag{2}
$$
Thus if $f_3$ stays bounded below in growing dimension, a positive fraction of the differing edges, in the joint random experiment, already belong to exponentially large components of forced parallel exchanges. They span a positive fraction of the transverse coordinates. The assertion permits the isometry and the marked edge to be correlated after conditioning on membership in $D$.

To verify the count, fix a geometric square of $H$. Its counterpart under a uniform cube isometry is uniformly distributed among geometric squares, with the missing side of a three-edge image uniformly placed. Conditional on the fixed square having three $H$-edges, the probability that $J$ has exactly the opposite edge missing is $f_3/4$. Averaging over the fixed square gives $f_3^2/4$. Different geometric squares contribute different parallel links. There are $(n-1)/4$ times as many geometric squares as host edges, so the expected total number of forced links divided by the host edge count is $(n-1)f_3^2/16$.

In any one direction the host edges are indexed by the $(n-1)$-bit strings on the other axes. A forced parallel link changes exactly one of these bits. Any induced binary cube graph on $s$ vertices has at most $s\log_2(s)/2$ edges. For completeness, split on the last coordinate, with part sizes $a\le b$, and apply induction. The cross edges number at most $a$ and the binary entropy inequality $H_2(a/(a+b))\ge2a/(a+b)$ yields the bound. Therefore twice the number of forced links in each realization is at most $\sum_{e\in D}\log_2|C(e)|$. This proves (1). Also $\Pr(e\in D)=2p(1-p)$ by transitivity and every parallel component has at most $2^{n-1}$ edges as its vertices. Bounding the rescaled logarithm by $a$ below the threshold and by one above it proves (2).

There are two immediate extremal applications. Counting the edges of a square gives $f_3\ge4p-2+2v$, where $v$ is the fraction of empty squares. Hence (2) applies to every fixed superhalf gap and also to a sequence with $p\to1/2$ and $\liminf v>0$. The argument makes no edge-optimality assumption. It excludes an exchange strategy requiring almost all differing edges of a random relabelling to fall in components of size $2^{o(n)}$. Large forced components could coexist with a vacancy-reducing exchange of other components.

## Location of compulsory links relative to prescribed omissions

For a fixed missing edge $e$ let $d_H(e)$ count its transverse directions in which all three other edges of the square are retained. For any prescribed set $M$ of missing edges, the expected number of forced links with their $B$-endpoint in $M$ is exactly
$$
                      (f_3/4)\sum_{e\in M}d_H(e).
$$
For each of these candidate squares the required $J$-event is exactly a three-edge square missing the parallel opposite of $e$, and this also ensures $e\in B$. For $N=n2^{n-1}$ and any $0\le a<1$ this gives
$$
 \Pr(e\in M\cap B,\ |C(e)|\ge2^{a(n-1)})
 \ \ge\
 \left[\frac{f_3}{4N(n-1)}\sum_{e\in M}d_H(e)-a p(1-p)\right]_+ .
$$
Indeed small components account for at most $a(n-1)|D|/2$ links even when all their links are counted, and each remaining $B$-endpoint supports at most $n-1$ parallel links. This version can mark edges of empty squares with many detours. No covariance assumption between empty squares and detour counts is used.

The companion replay directly constructs all cube isometries in dimensions two and three, tests every square-free input there, and repeats the link and entropy checks on the eight 24-edge maximizers in dimension four. It builds the compulsory pairs from the two independent edge masks and checks the integer forms of the counts and component inequality.

## Exact search over all selectable exchange witnesses

Give the differing edges $D=H\triangle J$ two colors. Keep $C=H\cap J$ in both descendants, give the red edges to $K$ and the blue ones to $L$. All edges outside $U=H\cup J$ are absent in both. Then $K,L$ are square-free precisely when $F\cap D$ contains both colors on every square $F\subseteq U$.

Every such coloring comes from a component exchange for some choice of witnesses. Write $A=H\setminus J$ and $B=J\setminus H$. Mark an edge switched if its new color differs from its original color (red on $A$, blue on $B$). On a full union square one can choose an $A$-edge and a $B$-edge with the same switch status. Otherwise every $A$-edge on the square has one switch status and every $B$-edge has the opposite, so they all have the same final color. Choose a compatible pair on each full square. Every resulting component has constant switch status and exchanging the marked components produces exactly $(K,L)$. The converse follows from the selected witness pair in each full union square.

The objective is a weighted cut with hard constraints. Discard all faces meeting $C$. Each face empty in $U$ contributes two to $E(K)+E(L)$, where $E$ counts vacancies. For every other incomplete face write $T=F\cap D$. It contributes one precisely when $T$ is monochromatic. Consequently take a constant term of one for each such face. If $|T|=2$, add a cut edge of weight one on $T$. If $|T|=3$, add the three cut edges on $T$, each of weight one half. When $|T|=1$ there is no cut edge. A bichromatic triple cuts exactly two of its pairs. Full union squares contribute zero vacancies and impose the hard constraint that $F\cap D$ is bichromatic. Therefore the sum of the constant terms, including twice the union-empty count, minus the weighted cut equals $E(K)+E(L)$ **exactly**. A strict cut gain over the original colors is equivalent to a strict reduction in total vacancy. If the two inputs are isometric, some child then improves on their common vacancy. At a common global edge maximum both descendants are themselves global maxima because their edge counts sum to twice the maximum. For inputs with deficits $d_H,d_J$ the two descendant deficits sum to $d_H+d_J$.

The exhaustive small test fixes one representative per isometry class for the first parent and ranges the second over **every** labelled square-free graph. It checks every coloring, every hard face of every admissible coloring, each cut evaluation, and both descendant sizes for maximum parents. In $Q_3$ this comprises 99 first-parent classes, 287,298 parent pairs and 35,217,305 colorings. Strict vacancy improvements preserving both individual edge counts do occur. For example the isometric 7-edge masks $(351,687)$ have one vacancy each and exchange to $(671,367)$ with none, using axis-major little-endian edge indexing. The companion higher-dimensional certificates treat the deficit-one cases.

There is an equivalent test on each fixed set of chosen witnesses. Collapse its components into vertices, and let each cut edge of the vacancy objective keep its weight. Between distinct components give it positive sign if its two original colors differ and negative sign if they agree. Switching a collection of components increases total vacancy by the signed weight of its boundary. Thus, if both parents minimize vacancy among global maxima, **every signed cut has nonnegative weight**, for every choice of the hard witnesses. Conversely these cut inequalities for all choices certify minimum *total* vacancy among all complementary descendants of the given pair. Integrating the threshold cuts of any real component labeling $t$ gives the corresponding inequality with each signed weight multiplied by $|t_C-t_{C'}|$. In particular, every desired separation between two original same-color edges of a deficient face ($|T|=2$ or $3$) must already be connected, after collapsing the hard witnesses, by a path of positive-weight edges between originally opposite colors. Otherwise taking one connected component of the positive edges gives a negative cut. This forces an actual alternating obstruction for each candidate split, with no independence assumption on component flips.

## Vacancies inherited from independently relabelled inputs

Let $q$ parent graphs on $Q_n$ be independently and uniformly relabelled by cube isometries. Their respective empty-square fractions are $v_1,\ldots,v_q$ and let $a=\prod_s v_s$. Every output supported in the union inherits each common vacancy, even for a global rule that sees all the inputs before deciding. For $n\ge5$ the random common-vacancy fraction $Y$ satisfies
$$
                \mathbb E Y=a,\qquad
                \operatorname{Var}(Y)\le a(1-a)/(n-1).
$$
Consequently for positive $a$ the common vacancies alone give $(1-o_{\mathbb P}(1))a$ whenever $(n-1)a\to\infty$. Adding an $\eta$-fraction of host edges outside the union can cover at most a $4\eta$-fraction of all faces.

Here is the finite orbit calculation. On functions of geometric squares take the uniform inner product. For centered $f$ let $T_f$ be the positive operator obtained by averaging $(g f)\otimes(g f)$ over uniform cube isometries $g$. It has trace $\|f\|_2^2$ and commutes with every such isometry. Translation characters split the space into blocks indexed by subsets $S$ of the axes. A square with moving axes $i,j$ ignores both bits, so a nonzero block has $S$ disjoint from some pair. For nonempty $S$ its orbit of blocks has at least $n$ members with identical traces. In the trivial translation block the coordinates are the unordered moving-axis pairs. A permutation-invariant matrix has entries depending only on the intersection size of two pairs. It acts by a scalar separately on constants, arrays $b_i+b_j$ with $\sum b_i=0$, and arrays with all row sums zero. Indeed its action is a linear combination of the identity, the sum of the two incident row sums, and the total sum. These mutually orthogonal spaces have dimensions $1,n-1,n(n-3)/2$. The constant component vanishes since $f$ is centered, and both remaining dimensions are at least $n-1$ for $n\ge5$. Thus $\|T_f\|_{\rm op}\le\|f\|_2^2/(n-1)$. This argument also works for $n=3$ where the row-sum-zero space is trivial. For $n=4$ that space has dimension two. The factor $1/(n-1)$ in the two-set inequality is sharp even for actual square-free graphs. Take the graph consisting of every edge of one fixed direction. Its vacancy indicator on a moving-axis pair is one minus the indicator that this distinguished direction belongs to the pair, and its centered part lies entirely in the $n-1$ dimensional scalar block.

For two fixed square sets of fractions $u,v$, their intersection fraction after independent relative relabelling has mean $uv$ and variance at most $u(1-u)v(1-v)/(n-1)$ by the operator bound. Condition successively on previous intersections and use total variance. If the previous fraction has mean $b$ and variance at most $b(1-b)/(n-1)$, the new variance is at most
$$
  [b v(1-v)+v^2b(1-b)]/(n-1)=bv(1-bv)/(n-1).
$$
This proves the displayed many-copy bound, including its dependence on $q$. The replay checks the underlying inequality on all pairs of subsets of the six geometric $Q_3$ squares and checks the iterated inequality for three copies of every such subset.

There is a second obstruction when all $q$ descendants preserve the multiplicity of each physical edge, as complementary colors do for $q=2$. A face with total input occupancy $T$ across the $q$ parents must be empty in at least $(q-T)_+$ children. For identical independently relabelled inputs let $Z$ have the actual face-count law $(f_0,f_1,f_2,f_3)$. Averaging the deterministic per-face inequality shows the expected mean child vacancy is at least $\mathbb E(1-(Z_1+\cdots+Z_q)/q)_+$ for iid $Z_s$. For two copies the sharper lower bound on the average is $v^2+v f_1+o_{\mathbb P}(1)$ in growing dimension. The constant term counts simultaneously empty faces, and the other term is one half of the fraction of faces where one parent is empty and the other has a single retained edge. Apply the same two-set orbit bound to each of these three intersection frequencies. The positive floors for fixed $q$ and positive $v$ place no restriction on globally chosen parents with specially correlated relabellings.

## Realizing a prescribed target as the number of copies grows

There is a converse for global exchanges followed by a vanishing proportion of deletions. Let $H,K\subseteq Q_n$ be any two square-free graphs of the same density $p$, and use $q$ independently and uniformly relabelled copies of each, with the target relabellings independent of the source relabellings. At each physical edge let $S$ count its occupied source slots and $T$ its occupied target slots. Allocate source edges to $\min(S,T)$ occupied target slots. One can initially allocate all $S$ slots, then delete the $(S-T)_+$ excess placed outside the target. The final children are subgraphs of their respective targets. Exactly $(T-S)_+$ target slots were lost at this physical edge. Both counts sum to the same value over the host since $H,K$ have equal size.

Each physical edge has independent binomial multiplicities $S,T\sim\mathrm{Bin}(q,p)$. Hence the expected deficit per host edge per copy, and also the expected proportion discarded from the source supply measured against the host edge count, satisfy
$$
     \frac{\mathbb E(T-S)_+}{q}
       =\frac{\mathbb E|T-S|}{2q}
       \le \sqrt{\frac{p(1-p)}{2q}}.
$$
Pointwise the slot deficit is the least possible for producing subgraphs of those specified targets. The choices can be deterministic once the copies are given. Thus $q\to\infty$ arbitrarily slowly suffices to approximate **any already attained equal-density target law** in mean edge disagreement, with global reassignment. For an $r$-edge uniformly relabelled motif its error probability is at most $r$ times the disagreement. A strict fixed density difference enters through $\mathbb E(T-S)_+/q$ in the same construction. This comparison alone does not produce a sparse-vacancy target at the limiting optimum.

Exact reassignment without deletions is also possible if the relabelling ensemble is allowed to be large and coordinated. Take one copy of each graph for every element of the full cube isometry group. Transitivity gives precisely $p|\mathrm{Isom}(Q_n)|$ occupied slots at each physical edge in either ensemble. Independent edgewise bijections between these slots yield the prescribed square-free targets exactly. The small replay checks all 87,380 source/target presence-word pairs through eight copies and 104 exact binomial inequalities.

## Coordinated translations for every square-free graph with quadratic rows

Let every directional indicator $f_i$ have binary algebraic degree at most two. Set $b_i=|2p_i-1|$, $B=n^{-1}\sum_i b_i$, and let $q=2^s\ge2$. There exist $q$ translations of the **original** graph and a reassignment of their physical edges into $q$ square-free children such that

$$
 v_{\rm child}\le B+\frac{1}{\sqrt{8(q-1)}}.
$$

This holds for every child, with every individual directional edge count preserved in each child. At every host edge the total number of copies containing it is preserved exactly. The translated family is indexed with multiplicity. Along any half-density quadratic sequence, the bounded-degree row theorem gives $B\to0$, so the number of copies may tend to infinity arbitrarily slowly.

Write $a_i=\Pr_h[f_i(x+h)=1-f_i(x)\text{ for all }x]$. For a pair of axes let $V_{ij}$ be its vacancy and $d_{ij}=[V_{ij}-(b_i+b_j)/2]_+$. The signed two-row identity of *quadratic_vacancy_bound.md* gives

$$
 4V_{ij}\le b_i+b_j+2^{-r_i/2}+2^{-r_j/2},
 \qquad 2^{-r_i/2}=b_i+\sqrt{2a_i},
$$

where $r_i$ is the rank of the polar bilinear form of $f_i$. Indeed a derivative in any direction is affine, and the absolute correlation of a rank-$r_i$ quadratic with an affine sign is at most $2^{-r_i/2}$. On the radical of the polar form, the derivatives define a linear functional. If it vanishes, $a_i=0$ and the absolute bias is $2^{-r_i/2}$. Otherwise half the radical consists of antiperiods, $a_i=2^{-r_i-1}$, and the bias is zero. In particular,

$
 \max(a_i,a_j)\ge2d_{ij}^2.
$$

Choose a uniform binary linear map $L:\mathbb F_2^s\to\mathbb F_2^n$ and take the translates indexed by $L(w)$. Mark a row $i$ when the image contains an antiperiod of $f_i$. For any marked row at any physical edge, translation by the corresponding index pairs the $q$ slots into complementary values. Replace that row in child $w$ by the parity of all bits except $i$, plus the first bit of $w$ modulo two. Both row multiplicity and the individual half-density are preserved. Keep each unmarked row from its original translated parent. Every square meeting a marked direction then has exactly one retained edge in that direction. On all other axis pairs every child retains its original pair vacancy.

For each row the antiperiod indicators at $L(w)$ for the $q-1$ nonzero $w$ are pairwise independent. Their sum has mean $(q-1)a_i$ and variance $(q-1)a_i(1-a_i)$. The second moment bound gives a probability at most $1/[1+(q-1)a_i]$ of missing all antiperiods, including the case $a_i=0$. Bounding the probability that a pair survives by that of its endpoint with larger $a_i$ gives

$
 \mathbb E V_{ij}^{\rm child}
 \le \frac{b_i+b_j}{2}+\frac{d_{ij}}{1+2(q-1)d_{ij}^2}
 \le \frac{b_i+b_j}{2}+\frac{1}{\sqrt{8(q-1)}} .
$$
Average over the pairs and choose a map attaining at most that mean. All children of the same map have identical pair vacancies.

A sharper version follows from the finite restriction argument in *quadratic_subface_descent.md*. On any empty $ij$-square, restrict to the nonempty affine slice on which both relevant first derivatives vanish. Its codimension is at most two. The restricted indicators $f,g$ have disjoint supports and a common zero. Hence
$
 \mathbb E(-1)^f+\mathbb E(-1)^g=1+\mathbb E(-1)^{f+g}\ge 1/2 .
$
Here $f+g$ is either constantly zero or a nonconstant quadratic with absolute bias at most $1/2$. A restricted row with bias at least $1/4$ has polar rank at most four. Restoring the two dimensions adds at most four to rank. If that original row was balanced, a radical antiperiod must lie outside the direction space of the slice. Adding this vector adds no polar rank and leaves at most one further dimension to restore. Thus every vacant pair meets either an unbalanced row of rank at most eight or a balanced row of rank at most six.

The former rows have $b_i\ge1/16$ and number at most $16nB$, so pairs meeting them have proportion at most $32B$. Every other vacant pair has an endpoint with $a_i\ge1/128$. Keeping the variance factor in the preceding second moment bound, the probability of missing that endpoint is at most
$
 \frac{1-a_i}{1+(q-2)a_i}\le\frac{127}{q+126}.
$
The same construction therefore gives every child vacancy at most $32B+127/(q+126)$. When $q+126>127n$, a union bound gives one map that meets all balanced rows of rank at most six. For this map each child has vacancy at most $32B$. In particular, if **every direction has density exactly one half**, this produces $q$ covered square-free children with all edge multiplicities preserved exactly, using at most the least power of two strictly larger than $127n-126$.

The finite residual bound also keeps the signs of the directional biases. Define $\nu_i=(1-2p_i)_+$ and $B_-=\mathbb E_i\nu_i$. For a pair of unbalanced rows the signed identity directly gives $V_{ij}\le(\nu_i+\nu_j)/2$, since each affine-twist correlation is bounded by the row's absolute bias. For a vacant pair with just one balanced row of rank above six and with no eligible balanced endpoint, the other row has $b_i\ge1/16$. The balanced row contributes at most $1/16\le b_i$ to the affine-twist term. Thus $V_{ij}\le \nu_i/2+b_i/4$ in that case. Two balanced rows above rank six have zero pair vacancy. Summing these bounds over pairs with no eligible endpoint costs at most $B_-+B/2$. Consequently the bounds $32B+127/(q+126)$ and $32B$ above improve to $B_-+B/2+127/(q+126)$ and $B_-+B/2$, respectively. Here $B_-+B/2=B+(1-2p)/2\le3B/2$.

For quadratic rows one can further bound the unresolved-pair cost by $9B/8$. In the mixed case let $g$ be balanced of rank at least eight. On the slice $L$ where both first derivatives vanish, its restricted signed mean is zero or has absolute value at most $1/8$. Indeed, in the latter case an antiperiod outside the direction space restores one dimension at zero rank cost, so the rank on $L$ is at least six. The other row $f$ consequently has restricted signed mean at least $3/8$. Its mean can only be $1$ or $1/2$. In the latter case its positive-bit set on $L$ is an affine flat of codimension two: a biased quadratic of rank two on its linear coordinates has its minority value at one of the four possible quotient points. The row $g$ would vanish throughout that flat, of full codimension at most four. Restoring an antiperiod first would then bound its rank by six. Hence $f$ is identically zero on $L$. If $c$ is the codimension of $L$, its original polar rank is at most $2c$, so the unbalanced row has $b_i\ge 2^{-c}$. It follows that $V_{ij}\le 2^{-c}(1+1/8)/2\le9b_i/16$. For two unbalanced rows the earlier bound is at most $(b_i+b_j)/2$. Summing gives the claimed $9B/8$. Either this estimate or the signed estimate $B_-+B/2$ may be used.

The mixed-pair constant is attained on $Q_{11}$. Use coordinates $i,j,u,v,t,z_1,\ldots,z_6$. Take $f_i=u x_j+vt$ and $f_j=z_1z_2+z_3z_4+z_5z_6+v x_i+u$ in binary arithmetic. Use full transverse parity on each other axis. The marked ranks are four and eight. The two signed biases are $1/4$ and zero. Both derivatives vanish precisely at $u=v=0$, where the first row is zero and the second is zero with probability $9/16$. Thus the marked pair has vacancy $9/64$. The replay checks all 28,160 faces.

The replay enumerates all square-free graphs on the two- and three-cubes. For two and four copies it checks every translation map, every physical edge multiplicity, every direction count and every child square, as well as the finite expectation bound. Every row on these cubes has algebraic degree at most two.

## Exact multiplicity exchange below half density without a restriction on the rows

Suppose an arbitrary sequence of input graphs on $Q_n$ has edge density $p_n\to p<1/2$. There are $q=O_p(n)$ isometric copies and a reassignment of their physical edge multiplicities into $q$ square-free children. Uniformly over the children, their densities tend to $p$ and their vacancy fractions tend to $(1-2p)^2$. The input rows may be arbitrary. This construction preserves the total number of occupied slots at each physical edge. It allows the directional counts of an individual child to change.

Choose $q=\lceil C_p n\rceil$ independent uniform isometries and let $c_e$ count occupied copies at the physical edge $e$. Each $c_e$ has binomial law with mean $qp_n$. For $C_p$ sufficiently large, Hoeffding's inequality and a union bound over $n2^{n-1}$ edges give $c_e\le q/2$ everywhere with probability tending to one. Also $\mathbb E_e|c_e/q-p_n|=o(1)$ for some sample with that property: its ensemble expectation is at most $1/(2\sqrt q)$, and Markov's inequality applies. Fix such a sample.

Choose an independent uniform cyclic ordering of the child indices in each direction (a uniform shift of one ordering suffices). At an $i$-edge, use parity of the $n-1$ transverse bits. Assign an occupied slot to the first $c_e$ children at even parity and to the last $c_e$ at odd parity. Two opposite parallel edges in a face occupy disjoint sets of children. Hence every child has at most two edges in every face. For a fixed child, the expected edge density is $p_n$. On a face with opposite pairs $(e,e')$ and $(h,h')$, its expected vacancy is
$$
 (1-(c_e+c_{e'})/q)(1-(c_h+c_{h'})/q).
$$
Each factor lies in $[0,1]$, and replacing its two counts by $qp_n$ incurs at most the sum of the absolute count deviations divided by $q$. Averaging over faces gives expected vacancy $(1-2p_n)^2+o(1)$. Varying a single axis ordering can change a child's density by at most $1/n$ and its vacancy by at most $2/n$. Bounded-differences concentration and a union bound over $q=O_p(n)$ children give simultaneous errors tending to zero. Every reassignment is a permutation of physical slots at that edge.

The achieved asymptotic vacancy is optimal. For a square-free child of density $p'$ and vacancy $v'$, let $s_i(x)$ be the signed incident edge flags, with values $1$ and $-1$. On a square, average the product of the two incident signs over its four corners. The result is $1$ for an empty square, $-1$ for two opposite retained edges, and zero for all other allowed patterns. Jensen's inequality applied to the sum of the $n$ signs therefore gives $(2p'-1)^2\le1/n+(1-1/n)v'$. This optimization uses the strict subhalf hypothesis in choosing a linear number of copies with every multiplicity at most $q/2$.

The replay enumerates all four individual side counts through eight copies under the half-capacity condition, and all pairs of cyclic offsets. It verifies each side's exact multiplicity, the exclusion of parallel double edges, and the displayed product formula.
