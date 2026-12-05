# Six-cycles in a regular graph without quadrilaterals

Let $G$ be a finite simple $k$-regular graph on $n$ vertices with no four-cycle as a subgraph. Set $s=k(k-1)+1$ and $r=n-s$. Its *leave* $D$ joins distinct vertices having no common neighbor in $G$. Write $t_v$ and $d_v$ for the number of triangles through $v$ in $G$ and $D$, respectively, and $c_v$ for the number of simple unoriented six-cycles through $v$ in $G$. Triangles through a vertex need not form induced components. Put

$$
 B=r^2-sr+k(k-1)^3.
$$

For each vertex $v$,

$$
 2\left[c_v+t_v+d_v+4\binom{t_v}{2}
 +2\sum_{T\ni v}\sum_{w\in T\setminus\{v\}}(t_w-1)\right]=B,
$$

where $T$ ranges over the triangles of $G$ containing $v$. Thus $c_v+t_v+d_v\equiv B/2\pmod2$ at every vertex. With $T(H)$ denoting the number of triangles of $H$ and $C_6(G)$ its number of simple unoriented six-cycles, summation gives

$$
 12 C_6(G)+24\sum_v\binom{t_v}{2}+6\bigl(T(G)+T(D)\bigr)=nB.
$$

### Counting six-step closed walks

Let $A$ and $L$ be the adjacency matrices of $G$ and $D$, $J$ the all-ones matrix, and $q=k-1$. Every vertex has exactly $k(k-1)$ other vertices joined to it by a two-step path. Distinct common neighbors would give a quadrilateral. Thus $D$ is $r$-regular, $JL=LJ=rJ$, and $A^2=qI+J-L$. On the diagonal,

$$
 (A^4)_{vv}=k^2+k(k-1),\qquad
 (A^6)_{vv}=q^3+3q^2+3q(n-r)+n^2-3nr+3r^2-2d_v .
$$

The first identity sums squares in row $v$ of $A^2$. The second expands $(qI+J-L)^3$, using $(L^2)_{vv}=r$ and $(L^3)_{vv}=2d_v$.

For $k\ge1$, let $P_j$ count nonbacktracking walks of length $j$ by their endpoints. We have $P_1=A$, $P_2=A^2-kI$, and $P_j=A P_{j-1}-(k-1)P_{j-2}$ for $j\ge3$. In the subtraction, a prescribed nonbacktracking suffix of length $j-2\ge1$ has exactly $k-1$ choices for a two-edge initial reversal that did not reverse again on entering the suffix. Consequently

$$
 P_6=A^6-(5k-4)A^4+(k-1)(6k-3)A^2-k(k-1)^2I.
$$

Substituting the preceding diagonals and $n=s+r$ yields $(P_6)_{vv}=B-2d_v$. The case $k=0$ follows directly from the empty graph and its complete leave.

A closed nonbacktracking walk of length six cannot have its last edge reverse its first edge. Removing those edges would give a closed nonbacktracking four-walk. In a simple graph such a walk would be a four-cycle. In a cyclically nonbacktracking six-walk, a repeated vertex separates two closed segments, each of length at least three. Thus either all six vertices are distinct or the walk consists of two triangles meeting at the repeated vertex. Distinct triangles share at most one vertex, since two triangles sharing an edge produce a four-cycle.

A simple six-cycle contributes two walks starting at any of its vertices. A triangle run twice contributes two at each of its vertices. Two distinct triangles through their common vertex contribute eight walks starting there, from two triangle orders and two orientations for each triangle. Each of their four other vertices supplies four starting walks. At $v$ the number of pairs for which $v$ is one of the four other vertices equals $\sum_{T\ni v}\sum_{w\in T\setminus\{v\}}(t_w-1)$. This counts all possibilities and proves the vertex identity.

### Consequences for the missing-order band

For even $k=2h$, triangle edges at a vertex pair off, so $t_v\le h$. Also $d_v\le\binom r2$. The vertex identity gives

$$
 \frac{k(k-1)((k-1)^2-r)}2-h-6h(h-1)
 \;\le c_v\le\frac B2 .
$$

Indeed the inner double sum is at most $2h(h-1)$. Across the prescribed band $(k+c+1)^2\le n<(k+c+3)^2$, fixed $c$ gives $r=O_c(k)$. Hence every vertex satisfies $c_v=B/2+O_c(k^2)$, with an explicit one-sided error above. The parity relation also restricts each candidate leave once the six-cycle counts are known.

The divisibility of the right sides alone cannot exclude any admissible order. Since $s$ is odd and $k(k-1)^3$ is even, $B$ is always even. The identity $s^2-k(k-1)^3=k^3-k+1$ gives

$$
 (s+r)B=s^3+r^3-(s+r)(k^3-k+1).
$$

Each integer $x$ satisfies $x^3\equiv x\pmod6$, so $6\mid nB$ holds identically. Additional information on triangle counts, six-cycles or the structure of $D$ would be needed for an order exclusion.

### Prior work and checks

W103 records the matrix identity and rank estimates in the adjacency-rank note. Its later pentagon argument gives an exact five-cycle count at each edge. The calculation here uses both the sixth moment and the triangles of the leave. [W103 adjacency rank](https://github.com/tharunekam/math-work/blob/c2916d664b34002e22fd87e2d4ecc9f7f6acee67/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/ADJACENCY_RANK.md) · [W103 pentagons](https://github.com/tharunekam/math-work/blob/6e263630bceae45b59bd0ccbd479e9c6a38a382e/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/pentagons/PENTAGONS.md)

`python check_sixth_moment.py` enumerates every labelled regular four-cycle-free graph on one through six vertices and verifies both identities vertex by vertex by enumerating simple cycles directly. It also checks the Petersen graph, its line graph, the incidence graph of the projective plane of order three, and a connected 41-vertex edge swap joining the latter two graphs. The last example has vertices in between fourteen and fifty-one six-cycles. The numerical receipt is in `check-results.json`.
