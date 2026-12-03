# Central lifts and initial growth for the standard modular Cayley graph

The exact target asks for a single peak for the entire list of shortest-word sphere sizes in each finite group. The arguments below determine an initial strictly increasing segment and express every later sphere through a smaller quotient. The remaining problem is to control the late spheres of that quotient. [Registered statement](../registered-statement.lean) · [Original question](https://mathoverflow.net/questions/515077)

## An exact formula from the central quotient

Take $n>2$, $G=\mathrm{SL}_2(\mathbf Z/n)$, $z=-I=S^2$, and $Q=G/\{I,z\}$. Write $s,t$ for the images of $S,T$. Use the standard symmetric generating sets upstairs and downstairs. Let $d_Q(q)$ denote distance from the identity. For $n>2$, $z\ne I$, $s=s^{-1}$, $T$ has order $n$, and $z\notin\langle T\rangle$. Each quotient coset has two elements.

1. If a shortest word for $q$ contains $s$, both signs above $q$ have length $d_Q(q)$. In any lift of the word one can exchange $S$ with $S^{-1}=zS$ at that occurrence. Projection gives the converse lower bound. Every element outside $\langle t\rangle$ has this property.
2. For each $k\bmod n$, $T^k$ has length $d_Q(t^k)$. If a shortest projected word contains $s$, apply the first point. Otherwise it lifts as a word of pure translations. The map from $\langle T\rangle$ to $\langle t\rangle$ is injective, so this lift is $T^k$.
3. For the other sign,
   $$
      d_G(-T^k)=1+d_Q(st^k).
   $$
   For the upper bound, lift a shortest spelling of $st^k$ and prepend the appropriate sign of $S$. For the lower bound, every spelling of $-T^k$ contains $S$ or $S^{-1}$. Its prefix preceding the first such letter consists of translations. Move that prefix to the end. This preserves the product because the prefix commutes with $-T^k$. Projecting the word after its initial $S^{\pm1}$ now gives $st^k$.

If $h_d$ is the quotient sphere size and $g_d$ the original one, these identities give
$$
g_d=2h_d-\#\{k\bmod n:d_Q(t^k)=d\}
           +\#\{k\bmod n:1+d_Q$st^k$=d\}.
$$
This uses only one quotient distance table. Each exceptional sign is delayed by at most two steps since appending $S^2$ changes the sign. Delayed cosets at distance $d$ have all their shortest words entirely in $t^{\pm1}$, so their only possibilities are $t^d,t^{-d}$. In particular $2h_d-2\le g_d\le2h_d+4$. For even $n$ the reduction modulo 2 followed by the sign map on $\mathrm{SL}_2(\mathbf F_2)\cong S_3$ takes both generators to odd permutations and kills $z$. The delay must then be two. If $a_d$ is the number delayed at $d$, the sharper formula is $g_d=2h_d-a_d+a_{d-2}$, with $0\le a_d\le2$ and negative subscripts interpreted as zero. At $n=2$ the sign quotient has trivial kernel and the original graph is the six-cycle.

## Strict growth before congruence identifications

Over the integers the projected modular group has the free-product presentation $C_2*C_3=\langle s,r\mid s^2=r^3=1\rangle$, with $r=st$. Its Cayley graph for $s,t,t^{-1}$ can be viewed as hexagons glued along alternating $s$-edges. To see the tree structure, use the Bass–Serre tree of the free product. Vertices of the Cayley graph correspond to edges of the Bass–Serre tree. Each degree-three $r$-coset and its incident degree-two $s$-cosets give one hexagon, with successive $s,t$ steps describing $(st)^3$. Each $s$-edge lies in the two adjacent hexagons. Contracting the degree-two vertices in the Bass–Serre tree leaves a tree on the hexagons. Equivalently this is the dart description of the triangular Farey map. [Farey maps and regular coverings](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/download/1723/916/)

Start from the $s$-edge at the identity with endpoint distances 0 and 1. When a new hexagon is entered on an edge with endpoint distances $m,m+1$, its four further vertices have distances $m+1,m+2,m+2,m+3$. Its two new entrance edges have minimum distances $m+1,m+2$. Paths entering another descendant hexagon cannot shorten these distances because the unique entrance edge already joins its two endpoints. Thus the contribution $H$ on one side of the starting edge satisfies
$$
  H=(x+2x^2+x^3)+(x+x^2)H.
$$
The full projected growth series is
$$
  1+x+2H=\frac{1+2x+2x^2+x^3}{1-x-x^2}.
$$
Its initial sphere sizes are $1,3,6,10,16,26,42$, followed by the Fibonacci recurrence.

In the infinite group $t^k$ for $k\ne0$ has reduced free-product syllable length $2|k|$, since $t=sr$. A generator $t^{\pm1}$ contributes at most two syllables, and $s$ at most one. Hence a geodesic of length $|k|$ representing $t^k$ cannot contain $s$. Both lifts have the same word-length parity by the mod-2 sign map. Their lengths are therefore $|k|$ and $|k|+2$. The identity coset has lengths 0 and 2. With the preceding sign formula the integral sphere sizes are $1,4,11,20,32,52,84,136,\ldots$, with $g_d=2h_d$ for $d\ge3$. They increase strictly.

Writing $F_0=0,F_1=1$, every matrix represented by a word of length at most $d$ has entries of magnitude at most $F_{d+1}$. In each row, an $S^{\pm1}$ step exchanges the coordinates up to sign; a $T^{\pm1}$ step replaces one coordinate by a sum or difference, keeping the other one. Thus the new larger absolute value is at most the previous sum and the smaller one is at most the previous maximum. This proves the bound by induction from the identity rows. For $n>2F_{d+1}$, entrywise reduction modulo $n$ is injective on this entire ball. Every finite quotient word lifts word for word, so the integral and finite sphere sizes agree through index $d$.

A sharper sufficient condition follows from the cost of alternating translations and rotations. Set $\alpha=27/20$. For a translation block of magnitude $j\ge1$, its Euclidean operator norm is
$$
\lambda(j)=\frac{j+\sqrt{j^2+4}}{2}\le\alpha^{j+1}.
$$
Direct squaring verifies the inequality for $j=1,2,3$. For $j\ge3$, the function $\lambda(j)/j$ decreases, so $\lambda(j+1)/\lambda(j)\le(j+1)/j\le4/3<\alpha$. Each rotation has norm one. Split a word into its maximal nonempty translation blocks and intervening rotation letters. There are at most one more of the former than there are rotation letters. Submultiplicativity gives operator norm at most $\alpha^{d+1}$, including words with some cancelling translations. Every entry has absolute value at most that norm. Consequently $n>2(27/20)^{d+1}$ is another sufficient condition for strict growth through radius $d$. It improves the Fibonacci criterion for sufficiently large $d$.

## Limits of expansion and the Chinese remainder theorem

For even $n$, write $e_d$ for the number of edges from layer $d$ to layer $d+1$. For $n>2$ each vertex has four distinct neighbors. Bipartiteness gives $4g_d=e_{d-1}+e_d$, including $e_{-1}=0$. This provides a parity check on layer data but does not prescribe the sign of the successive differences of $g_d$.

For coprime $u,v$, CRT identifies the group at $uv$ with the product of the groups at $u,v$. The four standard generators act on both component matrices simultaneously. The ball at radius $d$ is the paired image of words of length at most $d$; its elements need one spelling in common for the two prescribed components. Convolution of the two factor growth series computes the word metric for independent factor moves and does not apply to the registered metric. Likewise a diameter or spectral-gap estimate alone supplies no inequality for each consecutive pair of terminal spheres.

Conjugation by `diag$1,−1$` induces a length-preserving automorphism of $Q$: it fixes $s$ and interchanges $t,t^{-1}$. A future quotient computation could compress its orbits further, weighting each orbit by its actual cardinality. This observation involves no additional computation.
