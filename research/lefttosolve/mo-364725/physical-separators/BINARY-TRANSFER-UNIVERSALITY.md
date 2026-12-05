# Binary transfer windows on genuine exact simplex separators

The parent two-row theorem bounds every signed order-two minor of a masked composition of consecutive physical simplex boundaries by one. Order three is sharp. More generally, for every binary matrix $P$ with $b\ge1$ rows and finitely many columns, a genuine integral-exact relative simplex chart has a separating family of $b$ rows, one private row on each side, and a physical transfer window equal to $P$ up to independent signs on its rows and columns.

Choose a middle simplex $T$ with $k+1$ vertices. Choose $b$ distinct labels $i$ in $T$ and reserve two further distinct vertices $y,z$ in $T$. Take the interface ridges $r_i=T\setminus\{i\}$. Take exterior vertices $x_j$, one for each column, and let the higher cofaces be $h_j=T\cup\{x_j\}$. In the full simplex only two middle faces occur between $r_i$ and $h_j$. These are $T$ and $r_i\cup\{x_j\}$, with opposite length-two boundary products. The second face is private to the ordered pair $(i,j)$ within this window. Put $T$ on the first side, and put that second middle face on the first side exactly when $P_{ij}=0$. The resulting transfer is

$$
P_{ij}\,[r_i:T]\,[T:h_j],
$$

where brackets denote literal signed simplex boundary entries. Each of the last two factors is a unit depending only on its row or its column.

To put this construction on a proper exact separator, take a nonzero cell $(i_0,j_0)$. One may append an auxiliary column with a nonzero cell when the requested window is zero. Introduce on the first side the private $k$-face $p=T\setminus\{z\}$ and on the second the private $k$-face $q=(T\setminus\{i_0,y\})\cup\{x_{j_0}\}$. The union of $p,q$ has $k+2$ elements, so no middle chamber can contain both. Among the already assigned middle faces, $p$ is contained only in $T$, and $q$ only in $r_{i_0}\cup\{x_{j_0}\}$, which was assigned to the second side. Assign all remaining middle chambers containing $p$ to the first side and those containing $q$ to the second. Other chambers may be assigned freely. Both private rows share a middle chamber with an interface row.

Let $K$ consist of all faces containing none of the minimal generators $r_i,p,q$. Introduce one further exterior vertex $a$ outside every generator. Assign every still-free chamber $r_i\cup\{a\}$ to the second side. It contains neither private row, and this assignment makes every designated interface row meet both sides even when its requested binary row is zero. The first-side chamber $T$ contains every designated row. Then $K$ is a cone at $a$, and so is the full simplex $\Delta$. The integral relative chain complex $C(\Delta,K)$ is contractible by coning at $a$. Its relative $k$-element faces are precisely $r_i,p,q$, and it has no relative lower faces of cardinality below $k$. The boundary onto these rows is surjective. The next literal relative simplex boundary generates its integral kernel. Every chamber in $T,r_i\cup\{x_j\}$ and every chosen $h_j$ is an actual relative face. Thus the prescribed transfer occurs in a proper, integral-exact, surjective chart with physical signs.

The nine-vertex replay uses $k=4$, $T=\{0,1,2,3,4\}$, row labels $0,1,2$, $y=3$, $z=4$, exterior labels $5,6,7$, and cone vertex $8$. It takes $P=J_3-I_3$. Its two sides have 8 and 13 actual intermediate chambers. The full relative groups have ranks $5,21,34,26,9,1$ in consecutive cardinalities beginning at four. The signed transfer window is

$$
\begin{pmatrix}0&-1&-1\\1&0&1\\-1&-1&0\end{pmatrix},
\qquad \det=2.
$$

The executable checks $d h+h d=I$ on every relative basis simplex, every entry of the full consecutive product, the actual side separation, the normalized binary window, and its integer determinant. Its exact run is [BinaryTransferWindow.py](BinaryTransferWindow.py).

## The full transfer image for ridges in one middle simplex

The large binary windows above coexist with an actual unit basis of the full transfer image. This admits a general criterion on an arbitrary retained higher-face family $\mathcal H$. Let $R$ be any subset of the $k$-element facets of a single $(k+1)$-element simplex $T$, let $u$ be an arbitrary subset of middle simplices, and use the literal masked two-boundary composition. Put $E=\{x\notin T\mid T\cup\{x\}\in\mathcal H\}$. For each $r_i\in R$ form the graph on exterior vertices with edge $xy$ whenever $r_i\cup\{x,y\}\in\mathcal H$, where $x,y\notin T$ are distinct. Suppose that for each $i$, all vertices in $E$ belong to one connected component of this graph. The condition is vacuous when $|E|\le1$. Then a subset of actual higher-coface transfer columns forms an integral basis of the entire transfer image on $R$, and the chosen columns have a true unit minor.

Indeed any higher face failing to contain $T$ contains at most one $r_i$, since any two distinct facets of $T$ have union $T$. Every nonzero transfer from such a higher face is thus a physical singleton $\pm e_i$. Write $\epsilon=\mathbf{1}_{T\in u}$ and $b_i(x)=\mathbf{1}_{r_i\cup\{x\}\in u}$. The entries at an actual coface $T\cup\{x\}$ are exactly

$
[r_i:T]\,[T:T\cup\{x\}]\,(\epsilon-b_i(x)).
$

For each edge $xy$ in the graph for row $i$, the only two intermediate simplices between $r_i$ and $r_i\cup\{x,y\}$ are $r_i\cup\{x\}$ and $r_i\cup\{y\}$. Their physical products are opposite units. A change $b_i(x)\ne b_i(y)$ therefore produces a literal singleton $\pm e_i$.

Let $F$ be the set of rows admitting any singleton column, and choose one such higher face for each row in $F$. For each remaining row, $b_i$ is constant along every path, hence on $E$. After ignoring the singleton rows, every remaining coface column is zero or a copy of one fixed vector up to an overall orientation sign. If this vector is nonzero, choose any actual star coface giving it. Subtracting the matching signed multiple of that column from every other column leaves only rows in $F$, already spanned by actual singletons. Projecting off $F$ proves independence. The rows in $F$ and any one nonzero surviving row of the star vector give a triangular minor with diagonal entries $\pm1$. If the star vector vanishes, the chosen singletons alone suffice, with the empty basis allowed.

In a full relative simplex chart $C(\Delta,K)$ containing the interface rows, each $r_i\cup\{x,y\}$ is retained, since every superset of a face outside $K$ stays outside $K$. The graph condition is therefore automatic for arbitrarily many rows in one middle simplex. In other restricted charts it suffices to check the stated graph condition. Under exactness and a separating interface, this also supplies a literal basis of the intersection of the two side images. A general basis of this intersection can still have nonzero entries on multiple interface rows; this conclusion alone does not justify arbitrary physical row deletions.

There is a different sufficient condition on a full absolute simplicial chain chart. Suppose the original simplicial complex contains every subface of its retained higher faces, all those subfaces in the two lower grades are used in the chart, and the middle chambers are partitioned into sides separated by the designated rows $R\subseteq\partial T$. If $T\cup\{x\}$ is present, all its middle faces $r_i\cup\{x\}$ are present. For any two of them, their common $k$-element face is $(T\setminus\{i,j\})\cup\{x\}$. It lies outside $R$ since it contains $x$, and so is a private row. Two chambers meeting this row must be on the same side. Consequently $b_i(x)$ is independent of $i$ for each actual star coface. All nonzero star columns are already copies of the fixed row-sign vector up to an overall sign. Every other column is a singleton or zero. The same choice of actual singletons followed, if needed, by one star column gives the integral basis and unit minor. This argument on a full absolute simplicial chart uses the lower private rows. The argument on a full relative simplex chart uses the higher exterior cofaces. Mixed literal restrictions can remove both kinds of witnesses.

The window uses a subset of the higher generators. The full transfer lattice can have additional unit minors from other generators. The example limits a uniform minor bound for arbitrary selected windows and leaves the unrestricted registered extension problem open.
