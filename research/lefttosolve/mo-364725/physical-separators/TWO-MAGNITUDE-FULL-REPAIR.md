# Full-simplex repair for every two-magnitude primitive top relation

Let $R$ be any family of $k$-element old rows, $C$ any old $(k+1)$-element physical middle columns, and $B$ their signed simplex boundary matrix. Take the full ambient simplex relative to a subcomplex avoiding the rows, and use $C$ as the left middle mask. Assume an exterior vertex $a$ outside the selected old columns, so the higher coface $c\cup\{a\}$ supplies each original coefficient generator up to sign. Any column not incident to $R$ can be omitted. All higher cofaces used below contain a retained row. The full transfer matrix has columns $B d_h$ with $(d_h)_c=[c:h]$ and has image $\operatorname{im} B$.

Suppose $\ker B=\mathbb Z z$ in the integer group of actual selected chamber labels, with $z$ primitive. If the nonzero coefficients of $z$ have at most **two distinct absolute values**, the entire transfer image has an intrinsic integral basis drawn from actual higher cofaces. This extends the [two-disk full-ambient repair](PRIMITIVE-WITHOUT-INTRINSIC-TRANSFER-BASIS.md) to arbitrary geometry in every degree. Zero coefficients, mixed signs and arbitrarily many chambers are allowed.

If some coefficient has absolute value one, omit that chamber and take the singleton cofaces of all others. Their coordinate vectors and $z$ form a basis. This includes the case of only one nonzero magnitude, by primitivity. Assume the two magnitudes are $d,e>1$, so $\gcd(d,e)=1$. Let $z_d$ be $z$ restricted to indices of magnitude $d$. It is nonzero and cannot lie in $\mathbb Zz$, because it vanishes on the other nonempty magnitude class. Choose a retained row $r$ where $(Bz_d)_r\ne0$.

At this row let $U$ be the number of contributions $+d$ minus the number $-d$, and define $V$ similarly for magnitude $e$. The boundary equation is $dU+eV=0$ with $U\ne0$. After a common sign change, $U$ is a positive multiple of $e$ and $V$ a negative multiple of $d$. At least $e$ of the incident chambers have signed charge $+d$, and at least $d$ have signed charge $-e$. Choose $1\le u<e$ with $ud\equiv1\pmod e$, and set $v=(ud-1)/e$. Then $1\le v<d$. Select a set $S$ of $u$ positive and $v$ negative chamber occurrences. Its total signed charge is one.

For any distinct $c,c'\in S$, their union $h$ is a literal $(k+2)$-element higher coface of $r$. Exactly two middle facets of $h$ contain $r$, namely $c,c'$. Every other selected middle facet in this higher boundary lies outside $S$. Take the singleton cofaces $b\cup\{a\}$ for all $b\notin S$ and pass to the quotient by their coefficient generators. In this quotient $d_h$ is supported just at $c,c'$. The identity
$[r:c][c:h]=-[r:c'][c':h]$
shows that its two coefficients form a signed difference after switching generators by the incidences at $r$. In particular, other old chambers in $h$ need not be absent. They have been eliminated using their own physical singleton cofaces.

A tree on $S$ supplies $|S|-1$ distinct physical pair cofaces and identifies all these switched coordinates. Together with the singleton cofaces outside $S$ this gives $|C|-1$ coefficient vectors whose free quotient has rank one. The image of $z$ in that quotient is the sum of the signed charges on $S$, equal to $\pm1$. Appending $z$ yields a full integral coefficient basis. The $|C|-1$ original transfers of those actual cofaces consequently give an integral basis of $\mathbb Z^C/\mathbb Z z=\operatorname{im} B$.

More generally, the same tree proof applies to *any* primitive one-relation configuration admitting a row and a subset of its incident chambers whose signed charges sum to $\pm1$. The two-magnitude hypothesis guarantees such a row by the integer balancing argument above. The theorem anticipates no unit coordinate minor when the image itself is nonprimitive. It concerns intrinsic physical column selection and uses additional full-ambient higher simplices as stated.

## A partition test for arbitrary kernel rank

Let the integral kernel of $B$ have rank $d$. At a single actual row $r$, choose $d$ pairwise disjoint nonempty sets $S_1,\ldots,S_d$ of incident chambers. Choose one tree of genuine pair cofaces on each $S_j$ and take the singleton cofaces of all chambers outside their union. Each tree relation has exactly its two designated endpoints within the entire union. Every other contributing chamber fails to contain $r$. Thus eliminating the outside singleton coordinates and taking the tree quotients gives a free coefficient quotient $\mathbb Z^d$. On the original kernel its coordinate map is

$$
z\longmapsto\left(\sum_{c\in S_j}[r:c]z_c\right)_{j=1}^d.
$$

If this map is an integral isomorphism, the $|C|-d$ chosen physical higher transfers form an intrinsic basis. Conversely the specific singleton-and-tree choices in this construction yield a basis only if this map is an isomorphism. Indeed their lift generates a direct summand of rank $|C|-d$ in the coefficient group, and it maps isomorphically onto the quotient by the actual kernel precisely when the kernel maps isomorphically onto the residual $\mathbb Z^d$. This gives a concrete determinant test on the signed group charges for any chosen lattice basis of kernel cycles.

## Local higher witnesses without an unused global vertex

Only the selected chambers outside the sets $S_j$ require singleton coefficient lifts. It suffices for each such chamber $c$ to have a higher coface $h=c\cup\{v\}$ containing no other selected middle chamber. This can hold even when every ambient vertex belongs to some selected chamber. Each other selected chamber adjacent to $c$ can block at most one exterior vertex, its unique vertex outside $c$. If the number of distinct such blocking labels is less than $m-(k+1)$, a private higher coface exists for $c$. A uniform sufficient count is $m>k+|C|$. The row used for transfer makes a private higher coface eligible whenever its chamber has a retained incident row.

A triangular elimination also suffices. Order the chambers outside $\bigcup_j S_j$ so that each has an eligible higher coface containing it and no other chamber except earlier ones. The coefficient submatrix on those outside indices is triangular with unit diagonal and vanishes on all $S_j$. Its actual higher cofaces generate the entire integral outside coordinate group. The tree proof and its residual charge test now apply unchanged.
