# Linear vertex connectivity after deleting two large distances

Let $S$ be a set of $2s+2$ real planar points with no three collinear and exactly $s$ positive distances, with $s\ge8$. Let $t,L$ be integers satisfying
\[
0\le 3t\le s-5,\qquad L\ge2,\qquad 6(L-1)<s-t.
\]
Delete any two length classes among the $L$ largest global lengths from the complete graph on $S$. The remaining graph stays connected after deletion of any $t$ vertices. In particular deleting the two largest distances leaves vertex connectivity at least $\lfloor(s-5)/3\rfloor+1$. This would apply to every minimum counterexample starting with eighteen sites; the proof of this statement only uses the stated geometry and cardinalities.

## Angular differences on a semicircle

We use the following special case of Lev–Smeliansky. Suppose $A\subset\mathbb R$ has $k\ge2$ elements and $|A-A|\le3k-4$. Then $A$ lies on an arithmetic progression with common step $\delta>0$, whose largest and smallest occupied indices differ by at most $|A-A|-k$.

For a primitive integer set, translate its least element to zero, let its largest be $M$, and take $B=M-A$. The two sets have the same size and diameter. Lev–Smeliansky Lemma 1 gives $|A-A|=|A+B|\ge k+\min(M,2k-3)$. The assumed bound yields $M\le |A-A|-k$. To pass from reals to integers, translate one member of $A$ to zero and take a basis of the finitely generated free group spanned by the differences. In rank at least two, send successive basis elements to $1,H,H^2,\ldots$ for large integer $H$. This homomorphism is eventually injective on the finite set of differences. The image differences generate all of $\mathbb Z$ since the original differences generate the whole group; the integer set is primitive. Moreover its span grows without bound as $H$ increases, since some difference has a nonzero coefficient beyond the first basis element. This contradicts the integer bound. Rank one supplies the claimed real common step directly. [Lev and Smeliansky, Lemma 1, 1995](https://doi.org/10.4064/aa-70-1-85-91)

On an open semicircle of radius $R_i$, take $k_i$ sites and denote their number of distinct internal chord lengths by $d_i$. Chord length is strictly increasing in positive angular difference within that semicircle. Their set $A_i$ of real angles therefore satisfies $|A_i-A_i|=2d_i+1$ and $d_i\ge k_i-1$. If $2d_i+1\le3k_i-4$, the angular grid has occupied index span $M_i\le2d_i+1-k_i$. Every chord comes from a positive integer step $j\le M_i$ as $2R_i\sin(j\delta_i/2)$, where $M_i\delta_i<\pi$.

## Chord comparisons on two different radii

Take two such semicircles of different radii. Their centers and phases may be unrelated. Write $K=k_1+k_2$, $U=d_1+d_2$ and suppose both palettes lie in a common set of $s$ positive lengths. There are $m\ge U-s$ common lengths. Their strictly increasing index pairs $(a,b)$ lie on the graph
\[
 b=\frac{2}{\delta_2}\arcsin\!\left(\frac{R_1}{R_2}\sin(a\delta_1/2)\right).
\]
This graph is strictly convex or strictly concave throughout the interval containing the pairs. Indeed with $\rho=R_1/R_2$, the second derivative of $\arcsin(\rho\sin u)$ is $\rho(\rho^2-1)\sin u/(1-\rho^2\sin^2u)^{3/2}$, and on the observed range $0<u<\pi/2$ and $0<\rho\sin u<1$. The consecutive increments of the index pairs thus have distinct slopes, hence distinct positive integer increment pairs. There is at most one pair of Manhattan length two and at most two of length three. Consequently if $m\ge1$ the total Manhattan increment is at least $4(m-1)-4$. For $m=0$ the subsequent necessary inequality still holds trivially as its proposed lower bound is negative. On the other hand the total span is at most $M_1+M_2-2\le2U-K$. We get
\[
4(U-s-1)-4\le 2U-K,\qquad 2U+K\le4s+8.
\]
Since $U\ge K-2$, this forces $3K\le4s+12$.

A second estimate is useful when both semicircles have many sites. There are only two slopes of Manhattan length four other than the previously counted slope one. Thus the lower bound $5(m-1)-9$ also holds: the possible savings below five are at most three for slope one, four from the two length-three slopes, and two from the length-four slopes. This gives $3U+K\le5s+14$ and $4K\le5s+20$. In particular two distinct-radius open semicircles containing at least $(2s+5)/3$ sites each are impossible for $s>20$. This conclusion holds even when their centers differ and the angular steps are irrational multiples of $\pi$.

## The vertex cut

After the alleged deletion of $t$ vertices, at least $2s+2-t>12$ sites remain. If the surviving graph is disconnected, the [two-color cut bound](proof.md) leaves exactly one isolated site $x$ and a connected remainder. Relative to $x$, the other $2s+1-t$ sites lie on at most two circles, and each occupied radius belongs to the largest $L$ distance classes.

A shell with $k>6(L-1)$ points must lie in an open semicircle. Otherwise the origin, translated to $x$, belongs to the convex hull of its points and therefore to the convex hull of at most three shell points. For any point of the shell, one of those three sites has nonpositive dot product with it, giving a chord longer than the shell radius. Each one of the three sites can realize each of at most $L-1$ longer lengths with at most two sites on its circle. Thus $k\le6(L-1)$, a contradiction.

Every shell has at most $s+1$ sites. For larger shells the last observation puts them in an open semicircle, where a point at the end of the occupied arc sees at least $k-1$ internal lengths. As $2s+1-t>s+1$, there are two occupied shells. Each has at least $s-t>6(L-1)$ sites and lies in an open semicircle. Also
\[
 2d_i+1\le2s+1\le3(s-t)-4\le3k_i-4,
\]
so both inverse-difference bounds apply. With $K=2s+1-t$, the inequality $3K\le4s+12$ yields $2s\le3t+9$. But $3t\le s-5$ and $s\ge8$, a contradiction. The graph remains connected as claimed.

These conclusions constrain how a global counterexample could distribute its largest distances. They do not show that a counterexample must have a vertex cut of the prohibited size.
