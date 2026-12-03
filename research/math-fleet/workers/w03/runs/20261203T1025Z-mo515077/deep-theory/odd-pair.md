# Rootedness excludes the isolated pair of horizontal hexagons

Let $n>2$, $Q=\mathrm{SL}_2(\mathbb Z/n)/\{I,-I\}$ and $L_d=\{x:|x|=d\}$ for the registered projective word metric. The pair of hexagons in [the terminal-layer note](terminal.md) is a counterexample to a general boundary inequality in the integral graph. The following calculation shows that no translate of that exact pair can be an entire distance sphere in any odd congruence quotient.

## The inversion obstruction

Each $L_d$ is inverse-stable because the generators are symmetric. If a subset $P=L_d$ satisfies $Ps=P$, taking inverses yields $sP=P$. Left multiplication by $s$ acts without fixed points on the whole graph and preserves right adjacency. Thus, for each $j$, the number of vertices outside $P$ having exactly $j$ neighbors in $P$ must be even.

Every native hexagon is closed under right multiplication by $s$. Hence any union of such hexagons which is a full sphere satisfies the preceding evenness test, as does every translate which is a full sphere. For the two-face pattern under consideration, take the distinguished common neighbor to be the identity, put $r=st$, and set
$$
 P=F_+\cup F_-,\qquad F_+=ts\langle r\rangle\{1,s\},\qquad F_-=t^{-1}\langle r\rangle\{1,s\}.
$$
Left translation preserves the number of outside vertices of each adjacency multiplicity.

Here is an explicit calculation over the integers. In the table $\langle a,b,c,d\rangle$ means the matrix with rows $(a,b),(c,d)$, normalized by choosing its projective sign to give positive first nonzero entry. Let $N_+$ and $N_-$ be the outside vertex boundaries of the individual faces. Conjugation by $\mathrm{diag}(1,-1)$ gives $F_-$ and $N_-$ from $F_+$ and $N_+$, by sending $(a,b,c,d)$ to $(a,-b,-c,d)$.

| Set | Integral projective matrices |
|---|---|
| $F_+$ | $(1,-2,1,-1)$, $(1,-1,1,0)$, $(1,1,0,1)$, $(1,2,0,1)$, $(2,-1,1,0)$, $(2,1,1,1)$ |
| $N_+$ | $(1,-3,1,-2)$, $(1,0,0,1)$, $(1,0,1,1)$, $(1,3,0,1)$, $(2,-3,1,-1)$, $(2,3,1,2)$ |

These two rows follow by multiplying $tsr^i$ and $tsr^is$, $0\le i<3$, and then taking the exterior of their right $s,t,t^{-1}$ neighborhoods. The reflected rows and the two displayed rows have no repetitions except the identity common to $N_+$ and $N_-$. Every entry is bounded by three in magnitude. For $n\ge7$ projective equivalence of any two listed matrices modulo $n$ forces integral projective equivalence, since each entry of their sum or difference has magnitude at most six. The same table reduced directly at $n=3,5$ gives the following outside multiplicities.

| Level | $|P|$ | Outside vertices with one neighbor in $P$ | Outside vertices with two neighbors in $P$ |
|---|---:|---:|---:|
| $3$ | 6 | 0 | 3 |
| $5$ | 12 | 8 | 1 |
| $n\ge7$ | 12 | 10 | 1 |

At $n=3$ the two faces coincide. In every row the number in the last column is odd. Therefore no translate of $P$ is an entire sphere. At even levels any horizontal native hexagon is already ruled out by bipartiteness.

## What can still happen

Whenever a full horizontal native face lies in $L_d$ with $d>0$, each of its vertices has two same-layer neighbors in the face. Its third neighbor is necessarily a predecessor, so the face is an isolated component of the graph induced on $L_d$. Distinct horizontal native faces in a sphere are vertex-disjoint, since any shared $s$-edge would put all three neighbors of its endpoints in the sphere.

If a nonempty sphere consists entirely of such faces, the free left-$s$ action permutes the faces in pairs. Indeed, write $R=\langle r\rangle$. The only complete left coset of $R$ inside $R\cup Rs$ is $R$: any other such coset would have to equal $Rs$, forcing $sR=Rs$ and hence $R$ normal in $\langle r,s\rangle=Q$. In that case $|Q|\le6$, whereas $|Q|\ge12$ for $n>2$. Thus the setwise left stabilizer of a native face is a conjugate of $R$, of order three, and cannot contain the involution $s$. A putative example of this form requires both an even number of faces and even multiplicities of the outside neighbor classes. One even pair in the isolated configuration above fails the latter test. A sphere containing additional elements can restore inversion symmetry; the argument here does not exclude that possibility or control the sign at intermediate layers.
