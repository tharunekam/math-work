# Exclusion of the five-binary, nine-ternary circuit on ten varying labels

Consider the remaining rank-eleven bad-circuit case on exactly ten varying labels. The physical column circuit has twelve chambers. Its primitive signed integer relation $z$ has five coefficients nonzero modulo two and nine nonzero modulo three. There is no coefficient of magnitude six. The two supports intersect precisely at the chambers of magnitudes five and seven. The other three binary chambers have magnitude three. Use the preceding rank-eleven matching bound: at width ten the two high chambers are facets of the same simplex. All degrees and signs below refer to the actual simplex boundary.

Write $B$ for the five-chamber binary support and $T$ for the nine-chamber ternary support. Each proper subset of the twelve circuit columns is rationally independent. The five binary chambers, after removing their common core $S$ and renaming five varying labels, are the triples
$012,123,234,340,401$. Their five adjacent intersections are the only physical rows that can meet $B$: any row hits an even number of binary chambers, and only consecutive triples meet in a physical ridge. All five rows must be present, since otherwise the five columns would have rank at most four. This uses the previously settled minimal binary square. The high chambers are consecutive in this cycle because they are physical facets of a single simplex. By a dihedral renaming take them to be $H_0=S+012$ and $H_1=S+123$ in either weight order.

Choose any nine independent actual rows on $T$, forming a nonsingular square $M$. Its determinant is divisible by three because the ternary relation restricted to these columns has full support modulo three. The physical order-nine bound of four therefore implies $|\det M|=3$. Every row of $M$ has degree at least two. This conclusion uses the full support and the nonzero unit value of a single physical incidence modulo three.

## At most nine varying labels on the ternary square

For each varying label $x$ in $M$ put $d_x=\#\{T\text{ columns containing }x\}-\#\{M\text{ rows containing }x\}$. A perfect matching exists. On every such matching $d_x$ counts the edges adding $x$, so $d_x\ge0$ and their sum is nine. If the square has more than nine varying labels, some varying $x$ has $d_x=0$. Sort rows and columns by absence, then presence of $x$. The lower-left block vanishes; the two diagonal blocks are nonempty squares. Their determinants multiply to $\pm3$. A cubic-divisible nonzero physical square first occurs at order eight. Thus the two diagonal blocks have orders one and eight, and the order-eight determinant has magnitude three.

If the presence block is the singleton, its sole row is zero on all eight absence columns, so it has degree one. This was excluded. If the absence block is the singleton, its sole column meets just its own row $r$ because the lower-left block vanishes. That row still must meet an $x$-containing core chamber $c$ by its ternary degree bound. Since $r$ is $x$-absent and adjacent to $c$, it equals $c\setminus\{x\}$. The new singleton column is $r\cup\{y\}$. All core labels besides $x,y$ that were constant on the order-eight square remain constant on the enlarged square. This argument allows the entire off-diagonal block; in fact a core chamber containing $r$ can only be $r\cup\{x\}$.

The settled all-ground order-eight census has exactly one cubic square up to the physical symmetries and dual complementation. It has seven varying labels, with representative rows $41,49,52,74,82,84,100,104$ and chambers $116,53,57,86,90,105,106,108$ in subset bitmask notation. Thus the enlarged ternary square still has at most $7+2=9$ varying labels, contradicting the premise of more than nine. This covers singleton extensions as well as all first-appearance and reducible support cases. A direct overcount in the replay allows any off-diagonal attachment that touches a core chamber. On ten labels it gives 176 extensions of width seven, 468 of width eight, and 64 of width nine, with symmetry repetitions permitted.

## Three shared rows force a two-entry right-hand side

Let $V_B,V_T$ be the varying label sets of the respective binary and ternary squares. They have sizes five and at most nine. Their union is all ten varying labels. Indeed their chamber supports cover all twelve columns, have a common chamber, and any full-circuit row meets at least two chambers. Thus no label constant on all twelve columns can become varying by introducing a selected row: for a label present on every chamber, a row omitting it could meet at most one chamber. Labels absent on all chambers cannot occur on any occupied row. The same observation applies to the ternary square because its rows have degree at least two.

Consequently $I=V_B\cap V_T$ has at most four labels. It contains $0,3$ from the symmetric difference of the two common high chambers. At least $5+9-11=3$ actual rows belong to both squares. For such a row $r$ the set $H_0\mathbin{\triangle}r$ must lie in $I$, since every other label is constant on at least one of the two squares containing both faces. The five possible symmetric differences of $H_0$ with the binary rows $01,12,23,34,40$ (common core suppressed) are, respectively,

$$
\{2\},\quad\{0\},\quad\{0,1,3\},\quad
\{0,1,2,3,4\},\quad\{1,2,4\}.
$$

Among sets of size at most four containing $0,3$, only $I=\{0,1,2,3\}$ accommodates three of these. The three shared rows are exactly $S+01,S+12,S+23$. Label $4$ therefore occurs on no ternary-square face, since it is not ternary-varying and is absent from $H_0$.

Restrict the full integral relation to the nine chosen rows. There are precisely three columns outside $T$, the magnitude-three chambers $S+234,S+340,S+401$. Their sole possible facets without $4$ are $S+23,S+30,S+01$, respectively. The middle row $S+30$ is impossible because it meets exactly one binary chamber. Hence, for two orientation signs $\epsilon,\eta\in\{-1,1\}$,

$$
M z_T=3\epsilon e_{S+01}+3\eta e_{S+23}.
$$

Cramer's rule and $|\det M|=3$ express each entry of $z_T$ as a signed sum of two actual order-eight simplex-boundary minors. The all-ground absolute order-eight bound is three. Thus $|z_j|\le6$ for every $j\in T$. The high chamber of magnitude seven belongs to $T$, a contradiction.

The proof preserves the $11\times12$ row/column orientation in every lower cardinality $2\le k\le7$. The independent finite replay checks the overlap and all possible physical outside contributions separately at each of these six cardinalities, with no identification of rectangular primal and dual cases. [b5t9_gluing.py](b5t9_gluing.py)
