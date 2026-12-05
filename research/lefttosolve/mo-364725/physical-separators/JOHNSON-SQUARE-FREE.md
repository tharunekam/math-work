# Separators without an induced Johnson square

Let the coordinate rows have cardinality $k\ge2$, middle chambers have cardinality $k+1$, and higher cofaces have cardinality $k+2$. In a full absolute simplicial chain chart, partition the middle chambers into two sides separated by a marked row family $R$. Two chambers on opposite sides may share only a marked row. Give each physical row its standard simplex orientation. Consider the integral transfer to $R$ of the individual higher-coface boundaries restricted to the first side.

Join two members of $R$ when they have $k-1$ vertices in common. If this Johnson graph has no induced cycle of length four, every nonzero higher-coface transfer is the full signed boundary of a single middle simplex up to an overall sign. The supports of these transferred simplex boundaries are identical or disjoint. Thus one actual coface per distinct nonzero support gives an integral basis of the transfer image. Any choice of one row per support exhibits a unit minor.

To prove this, fix a higher face $h$. Its middle facets $h\setminus\{v\}$ are all present. Color the vertices $v$ by the side of the corresponding middle facet. For each cross-color pair $v,w$, the shared row $h\setminus\{v,w\}$ lies in $R$. Exactly one of the two opposite length-two products contributes on the first side, giving a unit. Same-color pairs give zero. If each color has two or more vertices, choose two in each. The four corresponding cross pairs give four marked rows. Two are adjacent precisely when their pairs have an endpoint in common. Thus these four induce a Johnson square, violating the hypothesis. If the column is nonzero, one color must therefore have a single vertex $v$. The first-side transfer equals $\partial(h\setminus\{v\})$ up to sign, using the vanishing of the full second boundary when the singleton belongs to the other side.

Suppose two distinct such middle simplices share a row $r$, so they have the form $r\cup\{a\}$ and $r\cup\{b\}$ with distinct $a,b\notin r$. Choose distinct $i,j\in r$. The four rows

$$
(r-i)+a,\quad (r-j)+a,\quad (r-j)+b,\quad (r-i)+b
$$

belong to their two full boundaries. Consecutive rows in this order, including the last and first, differ by a single exchanged vertex. The diagonals differ by two exchanged vertices. These four induce a second prohibited square. Hence different middle simplices giving nonzero transfer have disjoint boundary supports. Their actual transfer representatives are independent, and every other nonzero column is equal to one of them up to sign.

There is also a form for arbitrary mixed restrictions of the two physical boundary matrices. For each retained higher coface, color all its middle facets according to membership in the first-side mask, placing every absent middle facet in the other color. Record in $R^+$ every lower face of an observed cross-color pair, including lower faces absent from the given chart. Every signed masked transfer on the actual rows is the literal restriction of this full cut on $R^+$. If the Johnson graph of $R^+$ has no induced square, the preceding two arguments show that the full cut columns are disjoint simplex-boundary blocks with repeated signs allowed. Row restriction preserves disjointness and unit nonzero entries. Consequently one physical higher coface per surviving block still yields an integral basis of the restricted transfer. For a genuine separating full absolute chart one may simply test $R$, since every observed cross pair is a marked row.

The assertion concerns the transfer image at the separator. Any higher-coface exactness used to identify that image with the intersection of side images, and any subsequent gluing of bases in the two sides, are separate steps.
