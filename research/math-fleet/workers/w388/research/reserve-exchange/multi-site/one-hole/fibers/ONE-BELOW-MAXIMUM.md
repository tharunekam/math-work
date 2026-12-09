# One below the maximum number of exposed sites

Let $U$ be the finite survivor set after fixing all sieve rows except $k\ge5$. Each remaining row partitions $U$ into classes. Classes from different rows meet in at most one site. For two prime rows $p,q$, an interval of at most $pq$ consecutive integers satisfies this hypothesis. Let $r\ge1$ be the minimum number of survivors after choosing one class in each row and set $K=k(k+1)/2$.

**Theorem.** Suppose $|U|-r=K-1$. At most two minimizing tuples have exactly one private site in every chosen class. This bound is attained for every $k\ge5$ and $r\ge1$.

## The missing intersection

In such a tuple, denote the multiplicity of a covered site by $d$. The gap between $K$ and the number covered equals the number of pairs of labels whose classes miss one another, plus the sum of $\binom d2-1$ over all multiply covered sites. Indeed the private sites account for $k$, and every multiply covered site consumes precisely $\binom d2$ distinct pairs. When the gap equals one, no triple intersection occurs, precisely one pair misses, its two classes have size $k-1$, and all other classes have size $k$.

Call a row deficient if it has no class of size $k$. At least one row is deficient, since otherwise an arbitrary choice of $k$ classes of size $k$ covers at least $k^2-\binom k2=K$ sites. At most two rows are deficient if a qualifying tuple exists.

## One deficient row

Fix a participating class $A$ of size $k-1$ in this row. Choose a size-$k$ class in every other row. The sum of the sizes and the upper bound on pair intersections give a union of at least $K-1$ sites, hence exactly $K-1$. Every pair meets and there are no triples. All size-$k$ options in the other rows therefore meet $A$ at different sites. Options of the same row are disjoint, and options in different rows can be selected simultaneously. The $k-1$ sites of $A$ force each of the other rows to have exactly one size-$k$ class. Conversely, fix one such full class. Its intersections with the $k-2$ other full classes leave only two available positions for all participating choices of $A$.

For fixed $A$ call this auxiliary tuple the default choice. Each full class has one private point. In a qualifying tuple another row $j$ replaces its full class by a class of size $k-1$. That replacement must contain the default private point of each of the $k-2$ unchanged full classes. All their other sites are shared with $A$ or another unchanged row, or are in the old class of row $j$, disjoint from its replacement. Thus the replacement is unique for fixed $j$. Two different candidate labels would give two replacement classes containing the private points of $k-3\ge2$ common unchanged classes, violating the one-site intersection hypothesis. At most one tuple occurs per $A$, and at most two overall.

## Two deficient rows

Take any participating disjoint pair $A,B$ of size $k-1$ from these rows. It extends with *every* choice of size-$k$ classes from all remaining rows. Indeed the sum of sizes is $k^2-2$. The disjoint pair raises the union lower bound to $K-1$, so all other pairs meet and no three meet. This gives exactly one private site per class. Crossings with $A$ show that all size-$k$ class options across the other $k-2$ rows number at most $k-1$. Thus there are either one or two full tuples.

Let $a,b$ count the participating classes in the respective deficient rows and let $C$ count their disjoint pairs. When there is one full tuple, each full class has only three available positions after its crossings with the $k-3$ others. All participating weak classes avoid those crossings because each has a disjoint partner. We have $1\le a,b\le3$. At least $\max(0,a+b-3)$ coincident crossings occur on each of the $k-2$ full classes. Those sites are distinct across all full classes. Each nondisjoint weak pair can meet at most once. Hence

$$
C\le ab-(k-2)\max(0,a+b-3)\le 2.
$$

The last bound follows by checking $1\le a,b\le3$ at $k=5$. Larger $k$ can only decrease the upper bound.

If there are two full tuples they differ in a single row. Each of the $k-3$ common full classes has only two available positions after its crossings with the other common full classes and with *both* alternatives in the variable row. Every participating disjoint pair extends to both tuples, so all these crossings are unavailable to weak classes. As above,

$$
1\le a,b\le 2,\qquad C\le ab-(k-3)\max(0,a+b-2)\le1.
$$

The two full tuples give at most $2C\le2$ qualifying assignments.

## Sharpness and other minimizing tuples

In the sharp model from MAXIMUM-EXPOSURE.md, delete the shared site of two ordinary colors $i,j$, distinct from the color with two options. Both all-designated choices retain every private site and cover precisely $K-1$ points. Every former $K$-cover chose at least $k-1$ designated classes by the binomial bound in that paper, so contained the site deleted. The new maximum is $K-1$. The same construction with $r-1$ extra isolated sites gives the asserted least residual count $r$. Omitting the deleted mark in the fixed-core prime realization gives the same pattern under the prime-form and protected-set results specified there. This arithmetic realization concerns the stated fixed smaller-prime assignment.

For any qualifying tuple, freeing its two disjoint weak classes leaves exactly $r+2$ sites. The classes of each of these two rows are injective on this residual set. Otherwise one row could cover two sites and the other could cover a third, contradicting minimality. The two-dimensional face therefore has exactly $(r+2)(r+1)$ minimizing assignments. Varying one of the other $k-2$ coordinates contributes $r$ further minimizers for each coordinate. Thus a single qualifying choice implies at least $r^2+(k+1)r+2$ minimizing assignments in total.

In the sharp model, the two such faces together with their attached coordinate lines meet exactly on the line of the doubled color, containing $r+1$ choices. A minimizing tuple omitting at least two designated classes must omit exactly two by the earlier binomial estimate. These must be $i,j$, since otherwise the deleted point would lower the earlier bound again. Tuples omitting at most one designated class are on the indicated lines. Hence the total in the sharp model is $2r^2+(2k+1)r+3$, precisely two of which have every row singleton-private.

For $k=5,6$, deleting the specified mark in the two existing arithmetic tables gives 194,688 and 19,101,744 effective assignments. The corresponding covered maxima are 14 and 20. There are respectively 16 and 18 minimizing tuples, with precisely two singleton-private tuples in each. The companion script computes these counts from integer residues. The proof above is a mathematical argument. These finite data do not settle the full primorial Jacobsthal growth problem.
