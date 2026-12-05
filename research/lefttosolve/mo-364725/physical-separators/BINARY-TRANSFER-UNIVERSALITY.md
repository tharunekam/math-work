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

The window uses a subset of the higher generators. The full transfer lattice can have additional unit minors from other generators. The example limits a uniform minor bound for arbitrary selected windows and leaves the unrestricted registered extension problem open.
