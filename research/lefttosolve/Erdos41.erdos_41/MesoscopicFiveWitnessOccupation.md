# Robust integer five-witnesses at the natural spacing of two-sums

Assume an infinite $B_3$ set $A\subset\mathbb N$ has $A(u)\ge c u^{1/3}$ for all sufficiently large $u$. Let $E\subset A$ have $n$ vertices in an integer interval of length at most $L\le Dn^3$, with $D\ge1$. For all sufficiently large $n$ depending on $c,D$ and the growth threshold, whenever
\[
                      512Dn\le h\le L ,
\]
the following holds simultaneously for every integer interval $J$ of $h$ sites with $m=|A\cap J|\ge1$. At least $h/(256D)$ sites $y\in J+[-h,h]$ each have at least
\[
                 m/\bigl(46080D(1+3D^{1/3})\bigr)
\]
pairwise vertex-disjoint six-distinct witnesses $y+u_1+u_2=v+u_3+u_4$, where $v\in A\cap J$ and all four $u_j$ are in $E$. In particular $y\notin A$. The interval containing $E$ can be arbitrarily far from $J$. The lower endpoint $h\asymp n$ corresponds to the mean spacing of $n^2$ pair sums in length $O(n^3)$.

## Proper rows from a dense cloud

An unordered positive pair and a negative vertex give a unique proper signed $2-1$ representation: if the negative vertex is different from both positive entries, comparing two such labels forces the negative vertices and then the positive pairs to agree by $B_3$. Thus for all large $h$, the number of ordered distinct pairs of vertices anywhere in $A$ at absolute distance at most $h$ is at most $16 c^{-1}h^{2/3}$. To see it, append to each positive gap $a-b\le h$ every anchor $t\in A\cap[0,h]$ except $t=b$. The label $a+t-b$ lies in $[1,2h]$ and has at most two presentations after choosing which positive summand is $a$. Hence $(A(h)-1)\#\{(a,b):0<a-b\le h\}\le4h$. Both orientations give the bound above. This estimate is global; in particular its constant does not depend on the position of $E$.

Use the $\binom n2\ge n^2/4$ ordinary sums of distinct members of $E$, which are all distinct. Partition their interval into bins of $h$ consecutive integers using at most $4L/h$ bins. The sum of squared occupancies gives at least $hn^4/(64L)\ge hn/(64D)$ ordered pair rows $(P,Q)$ in the same bin. Diagonal rows cost at most $n^2/2$. Nondiagonal rows sharing a vertex cost at most $16c^{-1}nh^{2/3}$ by cancelling their common entry and applying the preceding global estimate. Taking $h^{1/3}\ge4096D/c$ and $h\ge512Dn$ leaves at least $hn/(128D)$ proper oriented rows in four distinct old vertices with $0<|\sum P-\sum Q|<h$.

For any fixed nonzero shift $d$, the positive pairs of its proper rows have pairwise disjoint supports, as do the negative pairs. If two positive pairs share $t$ and have respective other entries $a,b$, cancellation gives $a+\sum Q_2=b+\sum Q_1$. Identical $a,b$ identify the rows; otherwise $a\in Q_1$ by $B_3$, contradicting properness. Interchange signs for the negative pairs. Thus every shift has at most $n/2$ proper rows, and any fixed vertex touches at most two rows per shift. This argument includes shifts that are old gaps: those have no proper rows at all.

For each anchor $v\in A\cap J$ discard rows involving $v$, fewer than $4h$ since there are fewer than $2h$ admissible shifts. For $n\ge1024D$ at least $hn/(256D)$ rows survive. They furnish actual six-distinct integer obstructions with $y=v+\sum P-\sum Q$. Indeed a $y$ belonging to $A$ would force equality of two triples with different multisets: the two vertices of $Q$ do not occur on the other side. In particular the output cannot coincide with a used vertex. All outputs belong to $J+[-h,h]$.

## From weighted counts to disjoint obstructions

The total count with a labeled anchor is at least $mhn/(256D)$. There are at most $4h$ candidate sites. Those with fewer than $mn/(2048D)$ anchored rows together account for at most $mhn/(512D)$. Each other site contributes at most $mn/2$ rows by the fixed-shift bound. Thus at least $h/(256D)$ sites reach the threshold.

At such a site $y$, each five-element support occurs at most three times in the anchored count. Indeed the negative pair is determined by the sum of the five elements and $y$, since twice its sum is their total minus $y$; pair sums are unique. There are three choices of distinguished positive vertex. In the resulting five-uniform hypergraph the maximum vertex degree is at most $3(n+m)/2$. A positive vertex fixes a shift, with at most $(n+m)/2$ rows in the union of the cloud and anchors. At a negative vertex there are at most $n+m$ partners, each specifying the sum and thus the multiset of the positive triple. Greedily deleting the vertices of one edge destroys at most five times this degree in edges. Finally $\binom{m+2}{3}\le3h$ by local triple packing, so $m\le3h^{1/3}\le3D^{1/3}n$. These estimates give the claimed disjoint matching.

## Correlated exclusions across logarithmically many distant scales

There are constants $\epsilon,\eta>0$ depending on $c$ such that for every sufficiently large $h$ one can choose $K\ge\eta\log h$ pairwise disjoint clouds $E_i\subset A$ with the following simultaneous property. In every interval $J$ of $h$ sites with $m\ge1$ anchors, at least $\epsilon h$ sites $y\in J+[-h,h]$ each have at least $\epsilon m$ distinct anchors $v\in A\cap J$ for which at least $\epsilon K$ different clouds contain $\epsilon |E_i|$ **pairwise vertex-disjoint four-element representations** of exactly the same ordinary shift $y-v$. These shift representations avoid the designated anchor. For a fixed $(y,v)$ the four-element representations from all the indicated clouds are disjoint across the clouds as well. The five-element witnesses share that specified anchor.

In detail, $A(u)\le C u^{1/3}$ for large $u$ by $B_3$ triple packing. Choose a fixed $\lambda>1$ so large that $A(\lambda s)-A(s)\ge (c/2)(\lambda s)^{1/3}$. Use disjoint geometric clouds $E_i=A\cap(s_i,\lambda s_i]$ with $s_{i+1}=\lambda s_i$; taking integer $\lambda$ and integer $s_i$ suffices. They have $L_i=\lambda s_i\le (2/c)^3|E_i|^3$. The constraints $h\le\lambda s_i\le(h/(512DC))^3$, with $D=\max(1,(2/c)^3)$, provide $K=2\log_\lambda h+O_c(1)$ usable clouds.

For each triple $(y,v,i)$ divide its anchored proper-row count by $|E_i|$. The result is between zero and $1/2$. Summing over at most $4h$ possible $y$, $m$ anchors, and $K$ clouds gives at least $hmK/(256D)$, by the proper-row estimate for each $(v,i)$. Under the uniform distribution on these triples the mean is at least $1/(1024D)$. Repeatedly discarding conditionally small contributions first in $y$, then in $v$, then in $i$, leaves a positive fraction at each level with a positive lower bound on the final normalized count. For instance halving the mean threshold at each step and using the uniform upper bound gives constants depending only on $D$. Within a fixed cloud/shift each vertex touches at most two proper rows, so a greedy four-vertex matching retains at least one eighth of the counted rows.

The conclusion forces simultaneous representation in material from many different rank ranges at cube-root physical resolutions. The guaranteed sites lie outside $A$; the proof leaves open whether any old difference must occur among the persistent shifts, which would be needed for a contradiction.
