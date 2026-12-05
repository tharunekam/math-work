# Minimum external witnesses for critical edges in the zero residual

This hand proof strengthens the tight-lift identities in `critical-surplus-lifts.md`. It bounds every partial release of a minimum external witness and gives an unbounded-reuse example with all edges critical.

## Independence after releasing external vertices

Let $G$ be a finite simple graph, $I$ a maximum independent set of size $a$, and $J\subseteq I$. Put $j=|J|$, $z=a-j$, $U=V(G)\setminus N[J]$, and $W=V(G)\setminus(J\cup U)$. The independence number of $G[U]$ is $z$, since $I\setminus J$ attains this size and any independent set of $U$ extends by all of $J$.

Let $e$ be an edge of $G[U]$ with $\alpha(G-e)=a+1$. Among maximum independent sets $F$ of $G-e$, choose one minimizing $k=|F\cap W|$. Both endpoints of $e$ belong to $F$. Write

$$
B=F\cap W,\quad R=N_J(B),\quad s=|R|,\quad h=k-s,\quad L=F\cap U,
$$

where $N_J(D)=N_G(D)\cap J$, and put $U_D=U\setminus N_G(D)$ for $D\subseteq B$. Each root in $J\setminus R$ lies in $F$ because it could otherwise be added to $F$. Thus $|L|=z+1-h$. In the residual $G[U_B]-e$, the set $L$ is maximum because any larger independent set there extends by $B\cup(J\setminus R)$, exceeding $a+1$. Deleting an endpoint from $L$ and applying the corresponding extension bound in $G$ yields $\alpha(G[U_B])=z-h$, so $h\ge0$.

For every nonempty $S\subseteq B$, define

$$
r(S)=|R\setminus N_J(B\setminus S)|.
$$

These roots have all their $B$-neighbors in $S$. The edge $e$ survives in every $U_{B\setminus S}$ because both endpoints avoid $B$. Then

$$
0\le \alpha(G[U_{B\setminus S}]-e)-\alpha(G[U_B]-e)
\le |S|-1-r(S). \tag{1}
$$

The lower bound is inclusion of induced subgraphs. Take a largest independent set in the enlarged edge-deleted residual and adjoin $B\setminus S$ and $J\setminus N_J(B\setminus S)$. This gives an independent set of $G-e$ with fewer than $k$ members in $W$. By the choice of $F$, its size is at most $a$. The two adjoined classes have sizes $k-|S|$ and $j-s+r(S)$. Subtracting those sizes and $z+1-h$ gives (1).

In particular, for each $b\in B$, one has $r(\{b\})=0$ and

$$
\alpha(G[U_{B\setminus\{b\}}]-e)=\alpha(G[U_B]-e). \tag{2}
$$

Every $v\in R$ therefore has at least two neighbors in $B$. More generally, every nonempty $A\subseteq R$ has $|N_B(A)|\ge |A|+1$, by applying (1) to $S=N_B(A)$, for which $r(S)\ge |A|$. Consequently, after deleting any one $b\in B$, a matching from $R$ into $B\setminus\{b\}$ still exists by Hall's theorem. All of these statements hold for arbitrary finite simple graphs.

The distinction between two possible single-vertex releases is exact. With $d=z-h$, the independence number of $G[U_{B\setminus\{b\}}]$ is either $d$ or $d+1$. In the former case $e$ stays critical and the lift $B\setminus\{b\}$ is one below the global maximum. In the latter case $B\setminus\{b\}$ is tight and $e$ becomes noncritical. This follows from (2), $\alpha(G[U_B])=d$, and the fact that deleting an edge changes independence number by at most one.

## Quantitative consequences

Write $x_b=|N_G(b)\cap J|\ge1$ and $E=\sum_{b\in B}(x_b-1)$. Double counting the $B,R$ incidences gives $2s\le k+E$ and

$$
2h\ge k-E. \tag{3}
$$

If every $b\in B$ has exactly one positive-side anchor in $J$, the tight lift reduces residual independence by at least $\lceil k/2\rceil$, and $h\ge s$. If some members have more anchors, (3) records the exact excess incidence cost of allowing small $h$. This applies to the members of this particular witness. A large family of one-positive mixed vertices elsewhere in the graph does not put this property on the minimum witness.

For nonempty $S\subseteq B$, let $T_S=U_{B\setminus S}\setminus N_{G[U]}[L]$. Any independent set in $T_S$ extends $L$ in $G[U_{B\setminus S}]-e$, so

$$
\alpha(G[T_S])\le |S|-1-r(S). \tag{4}
$$

In particular, if a residual vertex has exactly one neighbor in $B$, it lies in $N[L]$. In a minimum-order C4-free counterexample to an increasing order bound $F_0(\alpha)$, deleting $N[L]$ gives the local size bound $|T_S|\le F_0(|S|-1-r(S))$. Here $T_S$ is proper since $L$ contains the edge endpoints. If $S=B$ and $e$ is locally noncritical in $U$, the left-hand difference in (1) is exactly $h-1$, so the right-hand bound in (1) is attained.

## A single witness boundary can support arbitrarily many edges

For $t\ge4$, take $G=C_{2t+1}$ on $0,1,\ldots,2t$ with cyclically consecutive edges. Use $I=\{0,2,\ldots,2t-2\}$. Every maximum independent set has $t$ gaps of unchosen vertices, each nonempty and with $t+1$ unchosen vertices total. Exactly one gap has length two. Its two endpoints are precisely the old roots with private neighbors. Thus $I$ is primary-optimal and its true positive set is $J=\{0,2t-2\}$. The graph is C4-free and every edge is critical, since deleting any edge produces the odd-order path $P_{2t+1}$.

The residual $U=\{2,3,\ldots,2t-4\}$ induces $P_{2t-5}$ with independence number $t-2$. Deleting an edge of this odd path splits it into an even-order path and an odd-order path, so every residual edge is locally noncritical. For each such edge $e=\{i,i+1\}$, the graph $G-e$ has a unique maximum independent set, obtained by taking alternate path vertices starting at either endpoint. Its $W$-part is

$$
B=\begin{cases}
\{2t-3,2t-1\} & i\text{ even},\\
\{1,2t\} & i\text{ odd}.
\end{cases}
$$

Each of these two sets occurs for exactly $t-3$ distinct residual edges. Each meets one old root, has $k=2,s=h=1$, and contains one mixed vertex and one private vertex, each with precisely one $J$-anchor. This attains (3) with $E=0$ and unbounded $t$. It rules out any graph-independent bound on the number of residual critical edges sharing a fixed external set $B$, even with all edges globally critical and the actual primary-optimal choice of $J$.

These cycles have minimum degree two and no high mixed supports. Closing (H2) still requires connecting the large moderate-support mixed class and the growing minimum degree to the composition or coverage of minimum witnesses. The pointwise inequality (1) and the tight-lift size bound (3) alone do not supply that connection.

There is also an arbitrary-$J$ sharpness family in which every member of $B$ is mixed and $k$ grows. For any integer $s\ge1$, use $C_{4s+5}$, $I=\{0,2,\ldots,4s+2\}$, $J=\{4,8,\ldots,4s\}$, and $e=\{0,1\}$. The endpoints avoid $N[J]$. The unique maximum independent set of $G-e$ contains $0$ and all the odd vertices. Thus $B=\{4r-1,4r+1:1\le r\le s\}$ has $2s$ members. Each member has two old anchors, one in $J$ and one in $I\setminus J$, with $h=s=k/2$. Here the chosen $J$ consists of old zero-private roots. The example establishes sharpness for the arbitrary-$J$ theorem, while the preceding example establishes unbounded reuse for the actual positive roots.

## Finite replay

Run `python minimal_critical_carriers_check.py`. The exhaustive part visits all 33,867 labeled simple graphs of orders one through six, every maximum $I$, every nonempty $J\subseteq I$, and every globally critical residual edge with positive minimum $k$. It checks all 1,080 such minimum witnesses, including (1) and (4) on 3,240 nonempty releases, (2) on 2,160 single releases, and (3). The cycle check separately verifies all 2,256 residual edge choices for $4\le t\le50$, and the all-mixed arbitrary-$J$ check verifies $1\le s\le50$. These are finite checks of the stated hand arguments.
