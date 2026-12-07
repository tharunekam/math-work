# What twelve-point equality forces

Suppose a 12-point set $S$ in the proposed 133-point geometry meets every plane in at most eight points and contains sixteen complete physical lines. The [density inequality](small-set-line-density.md) holds with equality. Then $S$ is the three-class transversal design from addition in the Klein four group. Its twelve intercalate planes cover exactly **78** points. Three further, distinct planes carry the three diagonal Pasches. This is necessary structure for an equality configuration; its extension to a full geometry remains open.

## The Latin square

Every point of $S$ has internal degree four. The proof of the density inequality shows that a plane containing a line of $S$ and a further point of $S$ meets $S$ in a six-point Pasch or a seven-point section. At a line the remaining nine points partition into parts of size three or four; the only possibility is three threes. As in the fifteen-point argument, the graph of uncovered pairs is a union of three cliques, now of size four. Its complementary internal lines give a Latin square in which each pair of entries in a row lies in a two-by-two intercalate.

Normalize one row to the identity by relabeling the columns and symbols. The permutation from this row to any other row is a fixed-point-free involution. Indeed, at any column, take the two intersecting lines representing the chosen rows in that column. Their Pasch intercalate provides the reverse pair in another column. On four symbols the three such permutations are precisely the double transpositions. The three other rows must be distinct, giving the translation action of $V=\mathbb F_2^2$. Write the points as $A_x,B_y,C_z$, so the lines are $A_xB_yC_{x+y}$.

## The twelve intercalate planes

For each nonzero $d\in V$ choose a coset $I$ of $\langle d\rangle$ in class $A$ and a coset $J$ in class $B$. The two $A$ points in $I$, two $B$ points in $J$, and two $C$ points in the coset $I+J$ form a Pasch. Their plane $P(d,I,J)$ contains exactly these six net points. There are four choices per $d$, hence twelve distinct planes by their different six-point traces.

For fixed $d$, distinct planes share one of the two-point coset pairs in just one class. Their third common point is the product of this pair. For different $d,e$, the two chosen $A$ cosets intersect at one $x$ and the two $B$ cosets at one $y$. The planes share the entire net line $A_x B_y C_{x+y}$, so they share no points outside $S$.

Each chosen six-point Pasch has a line of three opposite-pair products, one product in each class. Fix $d$. The two cosets in each class supply two labels $u_0,u_1$ for class $A$, $v_0,v_1$ for class $B$, and $w_0,w_1$ for class $C$. For each pair $i,j$ the three distinct labels $u_i,v_j,w_{i+j}$ form a physical line. A collision $u_0=u_1$ would place this point inside the intersection of the two planes with fixed $B$ coset $j$. Those planes already share the two $B$ points and their product $v_j$. The $A$ product lies outside $S$ and differs from $v_j$, a contradiction. The same argument applies to both other classes. Every pair of labels from different classes occurs together on one of the four lines, so cannot coincide. Labels from different $d$ occur in planes sharing only a net line and are also distinct. Thus all eighteen products are distinct.

Each intercalate plane contains its six net points, three diagonal products and four private points. The stated intersections already fill the common line of every two planes, so none of the 48 private points coincide. The union has $12+18+48=78$ points. The 12 net points have plane multiplicity six, the 18 products have multiplicity two, and the 48 remaining points have multiplicity one.

## The three diagonal planes

For each $d$ the six labels $u_i,v_j,w_k$ themselves form a Pasch, giving a plane $Q_d$. It differs from every original intercalate plane. For different difference classes no original plane contains even one of its six diagonal labels. For the same class, each $P(d,I,J)$ contains exactly three of the labels, on their prescribed diagonal line. The other labels would create an additional intersection with another intercalate plane. Accordingly $Q_d$ meets $P(d,I,J)$ precisely on this diagonal line and misses all twelve net points.

The three six-point Pasches on diagonal labels have disjoint point sets. No two can be in one plane. Among pairs of Pasches in the cyclic model the intersection has size two in 39 cases and size three in 39. In the noncyclic model the corresponding counts are 18 and 10.

The four private points of any original intercalate plane form a cap whose six pair products are precisely its six net points. This follows directly from the two plane models. The [verifier](twelve-point-net.cjs) checks this for every Pasch of both types, checks the three new Pasches, and reconstructs every common line among the twelve original planes.

Run `node twelve-point-net.cjs` together with the [local equality check](small-set-line-density.cjs).
