# Two optimizers at fixed deficit and sufficiently many prime rows

In the notation of ONE-BELOW-MAXIMUM.md, let $s=K-(|U|-r)$ and assume a minimizing tuple in which each row has exactly one private site. Call such tuples qualifying. The one-point intersection bound between classes in distinct rows is required throughout.

**Theorem.** If $k\ge 6s+3$, there are at most two qualifying tuples, and if there are two, they differ in precisely one row. Both are attained for every $r\ge1$ and every $k,s$ in this range. The separate one-deficit theorem gives the stronger threshold $k\ge5$ when $s=1$.

Say a selected row is full if its class has $k$ sites. Every selected row has at most $k$ sites, since it has one private site and at most one meeting with each of the other $k-1$ classes. A full row meets every other row at a distinct site and contains no triple intersection. If a row is not full, it belongs to a missing pair or to an intersection of multiplicity at least three. The exact defect budget is the number of missing pairs plus the sum of $\binom d2-1$ over all sites of multiplicity $d\ge3$. A missing pair involves two rows and a multiple intersection involves $d\le2(\binom d2-1)$ rows. Thus each qualifying tuple has at most $2s$ nonfull rows.

Fix a qualifying tuple. Hold its nonfull classes fixed and, in each of its full rows, choose any class of size $k$. Insert these replacements one row at a time, after the fixed classes. Each new class adds at least $k$ minus the number of previously inserted rows. The baseline tuple attains every one of these lower bounds because all meetings on a full class are distinct. The global union cap forces equality for every choice. In particular all the replaced full rows meet all other selected classes at distinct sites on the full rows.

If the reference tuple has $b$ nonfull rows, a fixed full class therefore has $b$ slots taken by them. All size-$k$ options in each other full row meet it in distinct additional positions, including across the different colors. Hence at most one size-$k$ option beyond the first ones occurs among the other full rows. There are at least three full rows by the assumed range, so across *all* the full rows at most one additional option occurs. Two extras could otherwise both be seen by a full row distinct from their rows.

## Distance between two qualifying tuples

For qualifying tuples $S,T$ let $h$ count changed rows, $m$ the unchanged full rows, and $c$ the unchanged nonfull rows. Assume $h\ge2$. In each unchanged full class $F$, its $h$ crossings with the changed classes of $T$ are distinct. At most one is the private site in the old tuple. Every other one lies on a changed old class: if it lay on another unchanged old class it would be a triple in $T$. A changed new class in row $j$ cannot meet the changed old class from the same row and meets each of the other $h-1$ changed old classes in at most one site. These incidences over different unchanged full classes are distinct, since otherwise $T$ has a triple on a full class. Therefore

$$
(h-1)m\le h(h-1),\qquad m\le h.
$$

Let $d_i^S=k-|S_i|$ denote the deficit of the selected class in row $i$. Summing these deficits gives twice the number of missing pairs plus $\sum_{d\ge3}d(d-2)$ over multiple sites, because each participating row on such a site loses $d-2$ distinct meeting positions. Consequently $D_S=\sum_i d_i^S\le2s$; more precisely $2s-D_S=\sum_{d\ge3}(d-2)$. The same estimate holds for $T$.

For each row choose the larger of the classes in $S,T$. Its union has size at least $K-\sum_i\min(d_i^S,d_i^T)$ by the one-point pair bound. The optimum cap $K-s$ applies to this mixed choice as well. Therefore $\sum_i\min(d_i^S,d_i^T)\ge s$, and $\sum_i\max(d_i^S,d_i^T)\le3s$.

Let $B_S,B_T$ be the sets of nonfull rows. Their union has at most $\sum_i\max(d_i^S,d_i^T)\le3s$ members. Outside $B_S\cup B_T$, at most one row can change, by the bound on additional size-$k$ options. The $c$ unchanged nonfull rows belong to this union, and do not count toward $h$. Thus

$
h\le 3s+1-c,\qquad k=h+m+c\le 6s+2-c.
$

This contradicts $k\ge6s+3$. All qualifying tuples are thus pairwise equal outside at most one coordinate. If two differ at row $i$, every other one agrees with both off $i$: changing any other coordinate would put it at distance at least two from one of them. A fixed full row outside $i$ has at least $k-2$ positions already taken by fixed crossings. Each option at $i$ meets it outside these crossings, so at most two distinct options qualify. The companion Lean file states this coordinate-line conclusion and the scalar double-count implication separately from the finite-set counting argument above.

## Sharp construction and an exact clique formula

Use the double-choice construction of MAXIMUM-EXPOSURE.md. Delete the shared sites indexed by the edges of any simple graph $G$ with $s$ edges on the $k-1$ ordinary colors. The two designated tuples keep all private sites. For a choice omitting $h$ designated classes, the previous union bound (before deletion) was $K-\binom h2$. All deleted sites except at most the edges of the graph induced by the omitted colors were covered by the designated rows. Thus the new union never exceeds $K-s$. Equality requires that the omitted color set form a clique, with the doubled color considered an isolated vertex. This applies for all $s\le\binom{k-1}2$, including the stated sharp range. Adding $r-1$ isolated sites preserves the desired residual count.

For an ordinary clique $H$ of size $h$, fix the designated choices outside $H$. Exactly $r+h$ sites remain. Each omitted ordinary color has precisely one forbidden site in that residual set when we insist that its final choice be undesignated. This is its junction with the unselected option of the doubled color. These $h$ exceptional sites are distinct; all other sites of the residual set are singleton choices at each omitted color. The number of injective choices avoiding those $h$ fixed assignments is

$$
D_r(h)=\sum_{j=0}^h (-1)^j\binom hj (r+h-j)_{h-j},
$$

where $(n)_a$ is the falling factorial. There are two choices in the doubled color when it is retained. When it alone is omitted, the $r+1$ residual sites include two designated private sites, leaving $r-1$ undesignated singleton choices. A distinct ordinary color cannot be omitted together with it in an optimal tuple, since the doubled vertex is isolated. Thus the total number of minimizing class tuples of this explicit model is

$$
r-1+2\sum_{H \text{ a clique of }G} D_r(|H|),
$$

including the empty clique. Isolated unused residue values are irrelevant: a minimizing assignment cannot choose a class containing none of the residual sites, since that redundant row could instead remove a survivor. The clique formula applies even outside the range of the two-optimizer theorem. The finite replay uses the actual primes and marks of prime-row-examples.json. It compares the formula to class-union enumeration for all ordinary-color graphs through $k=5$ at $r=1,2,3$ and selected six-color graphs, totaling 238 cases and 235,565,203 represented class tuples.

These statements govern the conditional fiber with the other residue classes fixed. They supply neither an asymptotic order for the unrestricted minimum survivor count nor a resolution of Erdős 687(i).
