# Edges with algebraically independent squared lengths

Let $S$ be a finite set of $n$ distinct points in the real Euclidean plane, with no three collinear. Choose any finite algebraically independent set $T$ of real numbers over $\mathbb Q$. Join two distinct sites in $G_T$ when their squared distance belongs to $T$. There are no assumptions on the other squared distances. This note proves

\[
 K_{3,115},\ K_{43,7},\ K_{27,8},\ K_{15,24}\ \not\subseteq G_T,
 \qquad
 |E(G_T)|\le n+\frac n2\bigl(114(n-1)(n-2)\bigr)^{1/3}\quad(n\ge 2).
\]

The first forbidden graph gives the edge estimate. The others use a simultaneous relabeling argument with smaller total cardinalities. The estimates hold for actual point sets regardless of any choice of diameter edges or coordinate field.

## Three pinned sites

We use the following field fact. If a finite $U$ is algebraically independent over $K$ and $L/K$ has transcendence degree at most $r$ in a common overfield, deleting at most $r$ elements of $U$ leaves a set algebraically independent over $L$. Indeed $\operatorname{trdeg}_K L(U)\ge |U|$. The tower formula gives $\operatorname{trdeg}_L L(U)\ge |U|-r$, and a maximal algebraically independent subset of $U$ over $L$ has this size or larger.

Fix three pins $p_1,p_2,p_3$ from $S$. Let $F$ be the field generated over $\mathbb Q$ by their three squared distances. The vectors $p_2-p_1,p_3-p_1$ form a basis, and their Gram matrix is invertible with entries in $F$, by polarization. If $x$ has coordinates $u,v$ in this affine frame, its three squared distances to the pins belong to $F(u,v)$. If in addition $|x-p_i|^2=c$ is prescribed, the coordinates satisfy a nonzero quadratic polynomial over $F(c)$, so their field has transcendence degree at most one over $F(c)$.

Consider common neighbors $x$ of the three pins in $G_T$. At most six have repeated spoke lengths. Indeed such a point belongs to a perpendicular bisector of one of three pairs of pins, and each of the three lines holds at most two sites. For all remaining common neighbors the three squared spokes are different elements of $T$.

Delete a set $E$ of at most three elements of $T$ so that $T\setminus E$ is independent over $F$, using $\operatorname{trdeg}_{\mathbb Q}F\le 3$. Three distinct squared spokes at one target cannot all belong to $T\setminus E$, since they belong to a field of transcendence degree at most two over $F$. Thus all targets with three different spokes are on at most nine circles about the three pins with squared radii in $E$.

Fix one of these circles with pin $p_i$ and squared radius $c$. Its targets with three distinct spokes have their two other squared spokes in $T\setminus\{c\}$. This set is algebraically independent over $\mathbb Q(c)$. Apply the field fact over $\mathbb Q(c)$ to $F(c)$, again of relative transcendence degree at most three. There are at most three exceptional labels such that the remaining labels are independent over $F(c)$. Since the two other spokes have joint transcendence degree at most one over $F(c)$, at least one has an exceptional label. Each of these three labels at either of the two other pins specifies a second circle with a different center. It has at most two common real points with the fixed circle. There are at most $3\cdot2\cdot2=12$ targets with distinct spokes on the fixed circle, and therefore at most $6+9\cdot12=114$ common neighbors in total.

The fixed side of three cannot be replaced by two in any absolute common-neighbor bound. Fix pins $(0,0),(1,0)$. For arbitrarily many targets choose their squared distances in pairs $(a,b)$ in a small open neighborhood of $(1,1)$ so that all $2k$ numbers are algebraically independent. The upper intersection of the two circles is $((1+a-b)/2,\sqrt{a-(1+a-b)^2/4})$. The squared-distance map is locally invertible there (its Jacobian determinant has absolute value $4y>0$). At each step one can also avoid the finitely many lines through any two preceding sites, since their preimages in the parameter open set have empty interior. Algebraically independent parameters can be chosen in the remaining open set by successively avoiding the zeros of countably many nonzero rational polynomials, or by the Baire category theorem on all $2k$ parameters. This gives general-position examples with $K_{2,k}\subseteq G_T$ for all $k$.

## Simultaneous binary relabelings

Take any biclique with distinct pins $a_i$ and targets $b_j$. Write $D_{ij}=|a_i-b_j|^2$. Its columns lie in an affine subspace of dimension at most three, since the column for $b$ is the fixed column $(|a_i|^2)_i$ plus $|b|^2\mathbf 1-2b_x(a_{ix})_i-2b_y(a_{iy})_i$. Equivalently the matrix of column differences from one fixed column has rank at most three. All its $4$-by-$4$ minors are integer polynomials in the occurring color variables and vanish at their algebraically independent values. They are zero polynomials. Each arbitrary replacement of every squared length in $T$ by a single bit therefore retains affine column dimension at most three. This reasoning applies even to replacements which admit no geometric realization.

There is an additional restriction for any three distinct pin rows. For an actual target let $b_1,b_2,b_3$ denote its squared distances to these pins, and put $x=b_2-b_1$, $y=b_3-b_1$. The pair $(x,y)$ is an invertible affine function of its planar coordinates by the noncollinearity of the pins. Therefore $b_1$ is a quadratic polynomial in $(x,y)$ with real coefficients common to all targets. The rows indexed by targets of the matrix with columns

\[
 (1,x,y,x^2,xy,y^2,b_1)
\]

have rank at most six. Every $7$-by-$7$ minor of this matrix is another zero polynomial in the independent color variables, as above. It remains zero under every binary replacement. For the eight possible binary triples $(b_1,b_2,b_3)$ in lexicographic order, the integer determinants resulting from omitting each of the eight rows in turn are

\[
 -4,\ -4,\ 4,\ 4,\ 4,\ 4,\ -4,\ -4.
\]

These small determinants can be checked by elimination or by the accompanying exact integer replay. Thus no three rows can exhibit seven distinct binary triples. If the whole replaced matrix had seven or more distinct binary columns, its affine dimension would have to be three. Indeed a coordinate projection to suitable $r$ rows is injective on any affine subspace of dimension $r$ (choose $r$ independent coordinate functionals on its direction space), and has at most $2^r$ possible binary images. Taking $r=3$ would produce seven distinct triples on three rows, a contradiction. Every such binary relabeling has at most six distinct columns.

Relabel the colors by independent fair bits. Fix two target sites. At most two pin rows have equal squared spokes to them, since they lie on the targets' perpendicular bisector. Make a simple graph on the color labels occurring in the other rows, joining the unequal labels from each row. For any unordered pair of labels there are at most four such rows. Each ordering specifies an intersection of two circles about different target centers, of cardinality at most two. If the graph has graphic rank $r$ (number of vertices minus number of connected components), it has at most $\binom{r+1}{2}$ edges. In fact a component of rank $s$ has at most $\binom{s+1}{2}$ edges, and these expressions sum to at most $\binom{r+1}{2}$. Thus $m$ pin rows imply $m\le 2+4\binom{r+1}{2}$. The binary profiles of the two targets coincide precisely if every graph component is monochromatic, an event of probability $2^{-r}$.

For $43$ pins, each pair of targets has coincidence probability at most $1/32$. Among seven targets the expected number of coincident pairs is at most $21/32<1$, although at most six profiles force at least one pair. For $27$ pins the probability is at most $1/16$, giving at most $28/16<2$ in expectation among eight targets, where six profiles force at least two pairs. For $15$ pins it is at most $1/8$, giving $276/8<36$ among twenty-four targets. At most six profiles there force at least $6\binom{4}{2}=36$ coincident pairs by convexity. This proves the three additional biclique exclusions.

## A bounded relation even for algebraic or rational labels

The binary argument and a weaker three-pin bound hold without transcendence. Suppose instead that on the selected labels $T$ no nonzero homogeneous integer polynomial vanishes which uses at most 21 variables, has total degree at most nine, and has sum of absolute coefficients at most $H=1{,}290{,}240$. This property is invariant under a common nonzero rescaling. For example any positive singleton has it, even if the label is rational. The prohibition only concerns bounded integer coefficients.

All polynomial relabelings in the preceding binary argument are still valid. A column-difference $4$-by-$4$ minor uses at most 20 color labels (four rows and five columns), has homogeneous degree four and has sum of absolute coefficients at most $4!2^4$. In the $7$-by-$7$ feature minor there are at most $3\cdot7=21$ labels. The respective degrees of the feature columns are $0,1,1,2,2,2,1$ and their coefficient norms are at most $1,2,2,4,4,4,1$. Determinant expansion gives degree nine and norm at most $7!\,2^2\,4^3=H$. A repetition of a label does not raise either bound. Each such minor vanishes at the true values, hence is a zero polynomial by the hypothesis. The three binary biclique exclusions therefore all hold.

There is also no $K_{3,1897}$ with this weaker assumption. Again remove the at most six targets with a repeated spoke. Consider the three-element sets of labels at the remaining targets. Seven pairwise disjoint label sets could be assigned seven different binary triples on the three pins, violating the nonzero determinants above. Thus a maximal pairwise disjoint family has at most six sets and their union has at most 18 labels. Every remaining target meets this union by maximality, and is on one of at most 54 circles with one of three pin centers.

Fix such a circle centered at $p_i$. Translate $p_i$ to zero. For targets $q$ on this circle $|q|^2$ is fixed, so their other two squared spokes $(u,v)$ depend affinely and invertibly on the coordinates of $q$: the linear part consists of two independent rows from the other pins. Consequently all pairs $(u,v)$ lie on a single nonzero conic. For any six pairs the evaluation determinant on $1,u,v,u^2,uv,v^2$ vanishes. This is a homogeneous color polynomial of degree eight, using at most 12 variables, of coefficient norm at most $6!$. The hypothesis again makes it a zero polynomial. Six targets having pairwise disjoint two-label sets could assign their pairs the interpolation nodes $(0,0),(1,0),(2,0),(0,1),(0,2),(1,1)$. Their evaluation determinant equals 4, a contradiction. The two labels at each target are different because repeated spokes were removed.

Take a maximal family of $h\le5$ pairwise disjoint two-label sets on the fixed circle. Every target meets their union of $2h$ labels. Each label occurs at most four times on this circle, since at each of the two other pins its own circle has at most two intersections with the fixed one. This yields at most $8h$ incidences. Each of the $h$ chosen targets contributes two incidences, leaving at most $7h\le35$ targets total. Including the initially removed targets gives $6+54\cdot35=1896$ common neighbors.

## Global consequences

If $m=|E(G_T)|$, the three-pin bound gives $\sum_v\binom{\deg v}{3}\le114\binom n3$ by counting triples of neighbors of one site. Since $6\binom{s}{3}\ge(\max(s-2,0))^3$ for integer $s\ge0$, convexity and the mean degree $2m/n$ yield the stated bound on $m$.

In particular, in any sequence of such sets with $n$ tending to infinity, every transcendence basis selected from the squared-distance palette accounts for $O(n^{5/3})$ of its $\binom n2$ unordered edges. The complementary labels account for $\binom n2-O(n^{5/3})$ edges. Each single positive length occurs at most $O(n^{4/3})$ times by the planar unit-distance upper bound after scaling. Thus the number of labels omitted by each such basis is $\Omega(n^{2/3})$ for large $n$. [Székely, Theorem 4, *Crossing Numbers and Hard Erdős Problems in Discrete Geometry*](https://www.cs.tau.ac.il/~michas/szekely.pdf)

The bounded homogeneous relation version gives the same edge and complementary-edge estimates with $1896$ in place of $114$. In particular choose $T$ inclusion-maximal in the actual palette subject to avoiding the bounded relations. For large $n$, each of at least $\Omega(n^{2/3})$ omitted labels $z$ participates in an integer relation of degree at most nine and coefficient norm at most $H$ involving $z$ and at most 20 members of the common $T$. Indeed maximality gives a nonzero polynomial on $T\cup\{z\}$ in the specified range. It must involve $z$. Each nonzero coefficient when it is regarded as a polynomial in $z$ is a homogeneous polynomial on $T$ with no greater degree, support size or coefficient norm, so its evaluation is nonzero by the defining property (also when the coefficient is a nonzero constant). Thus the relation gives an actual algebraic equation for $z$ over the field of those at most 20 labels. This statement applies even when all squared distances are rational.

A minimum counterexample with $n=2d+2$ satisfies these conclusions. They place an upper bound on the contribution of an independent subset of its squared lengths, and leave open the case of a predominantly algebraically dependent palette. In particular a configuration with entirely algebraic coordinates has an empty transcendence basis for its squared lengths. No connection from the estimates here to small multiplicative rank, a rich circle, or the required lower bound of $\lfloor n/2\rfloor$ has been established.
