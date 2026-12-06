# A square-root degree bound from neighboring subcube partitions

Suppose every face of a spanning graph on \(Q_n\) contains zero, two opposite, or three retained edges. Its mean degree \(D\) satisfies
\[
                         D^2+D\le4n.
\]
This improves the earlier \(O(n^{2/3})\) bound in [far_corner_bicliques.md](far_corner_bicliques.md). A finite robust version forces a singleton or adjacent-two square with positive frequency already on the scale \(p\gg n^{-1/2}\). Sharpness of the square-root rate remains open.

## The orientation between two boundary tiles

Use the subcube partition characterization in [missing_edge_subcube_partitions.md](missing_edge_subcube_partitions.md). Each vertex belongs to one coordinate tile \(A\); its retained axes \(R\) are the fixed coordinates and its missing axes \(M\) are the free ones. No two tiles fix exactly two coordinates to opposing values.

For \(i\in R\) and \(x\in A\), let \(Y_i(x)\) be the tile across the \(i\)-edge, containing \(x^i\). For distinct \(i,k\in R\) put \(g_{ik}(x)=1\) when \(Y_i(x)\) fixes \(k\). The two tiles \(Y_i(x),Y_k(x)\) are distinct: if one contained both neighbors it would contain \(x\). Their possible opposing coordinates are \(i,k\), and in each of those the corresponding neighbor tile fixes its own flipped coordinate. Exactly one opposition is required, so \(g_{ki}=1-g_{ik}\). This makes \(g_{ik}\) a Boolean function on \(A\) determined by each of the two neighbor-tile labels.

For \(b\in M\) define \(W_b(x)=\{i\in R:Y_i(x)\text{ fixes }b\}\). This is exactly the neighborhood of \(b\) in the rooted far-side graph of the preceding note, since \(x^b\) is in \(A\) where the \(i\)-coordinate is fixed. There is an exact Boolean derivative identity
\[
          g_{ik}(x)\mathbin{\oplus}g_{ik}(x^b)
                     = {\bf1}_{\{i,k\}\subseteq W_b(x)}.          \tag{1}
\]
If one neighbor tile is free at \(b\), its label and therefore \(g_{ik}\) stay the same. If both fix \(b\), then \(Y_i(x),Y_k(x^b)\) oppose at \(b\). Their only further possible opposing coordinates are \(i,k\), where the opposition counts sum to \(g_{ik}(x)+1-g_{ik}(x^b)\). Exactly one further opposition is forbidden, so the Boolean value changes.

## Incidence at one vertex

Fix \(b,c\in M\), and list the four steps on their square in order \(b\) at \(x\), \(c\) at \(x\), \(b\) at \(x^c\), \(c\) at \(x^b\). For each \(i\in R\), the four memberships of \(i\) in those neighbor sets are the four physical retained flags one layer across in direction \(i\). Its word is thus zero, a parallel pair, or one of the four triples. By (1) any two distinct rows have even dot product modulo two, as the sum of Boolean differences around a square is zero. Each triple word can therefore occur at most once.

Write \(A_b=W_b(x)\), \(A_c=W_c(x)\). Their common labels require the two root positions; the only possibilities are the two triples containing both, so \(|A_b\cap A_c|\le2\). Suppose both have size at least three and meet. If there is just one common label, each difference has at least two. A one-sided root signature can occur only as its own parallel word or as one prescribed triple. Hence each parallel word occurs. No triple is orthogonal to both perpendicular parallel words, contradicting the common label. If there are two common labels, both root-containing triples occur, jointly precluding both parallel words. Only the two further, distinct one-sided triples can then appear. Consequently the only intersecting pair with both sizes at least three consists of two distinct size-three sets meeting in exactly two elements.

The sets of size at least four are disjoint from all other sets of size at least three. The binary incidence vectors of the size-three sets have self-dot one and distinct-pair dot zero, so they are linearly independent on the retained labels they use. In particular there are at most as many such sets as participating retained labels. Thus the number \(e_x=\sum_{b\in M}|W_b(x)|\) satisfies
\[
                         e_x\le 2|M|+|R|.
\]
Charge up to two units to each small or triple column. Charge the excess of the triples and all units of the large disjoint columns to their respective disjoint groups of retained labels. Every pair of incident retained edges at a corner is a far pair at the opposite corner. The allowed face types make each such pair cross \(R,M\) at that opposite corner. Therefore \(\mathbb E e_x=\mathbb E\binom{|R|}{2}\), and \(\mathbb E|R|^2\le4n-D\) gives the claimed bound.

For arbitrary probability weights \(\pi\) on directions let \(\alpha=\max_i\pi_i\), \(s_x=\pi(R)\), \(t_x=\sum_{b\in M}\pi_b \pi(W_b)\), \(p_\pi=\mathbb E s_x\). Every subfamily of the triple columns has at least as many participating labels by the same independence argument. Hall's theorem gives distinct representatives. Each triple's excess above \(2\alpha\) is at most the weight of its representative; large columns are disjoint and use other labels. Hence \(t_x\le\alpha[2(1-s_x)+s_x]\). The weighted far-pair count gives \(2\mathbb E t_x\ge p_\pi^2-\alpha p_\pi\). In particular
\[
                       p_\pi^2+\alpha p_\pi\le4\alpha.           \tag{2}
\]

## A finite forcing estimate on arbitrary square-free graphs

Let \(p=p_\pi\) now be the density of an arbitrary square-free graph. For two iid axes give collisions contribution zero. Let \(a,\delta\) be the resulting unnormalized frequencies of adjacent-two squares and of singleton-or-adjacent-two squares respectively. Keep the \(R,M\)-oriented far-pair graph at each root as before even when its faces have other types. The exact far count from [far_corner_bicliques.md](far_corner_bicliques.md) gives \(2\mathbb E t_x\ge p^2-\alpha p-a/4\). Write \(s=s_x\), \(t=t_x\).

In the exact class this graph cannot contain the following seven-label tree even with additional edges between its labels. Two missing labels \(b,c\) meet a common retained \(i\) and have two further retained neighbors apiece, with all five retained labels distinct. Our overlap result requires two such columns to have size three and union size four, whereas this tree uses five retained labels.

Here is a collision-free supersaturation estimate at \(t>40\alpha\). Repeatedly delete retained vertices of remaining neighbor weight below \(t/(4s)\) or missing vertices below \(t/[4(1-s)]\). At least \(t/2\) edge weight remains since each discarded vertex is charged just once. Choose an ordered first edge \(i,b\), then a distinct second neighbor \(c\) of \(i\), then two further retained neighbors of \(b\) and two of \(c\), requiring new labels at each step. Excluding all earlier labels costs at most \(4\alpha\) of any neighborhood; the relevant degree thresholds are at least \(10\alpha\). Thus the total probability of this ordered, distinct tree is at least \(t^6/[2\cdot8^5s(1-s)^4]\). For all \(t\) this remains a lower bound with numerator replaced by \((t-40\alpha)_+^6\); use zero on a trivial shore.

With seven distinct axes the presence of this tree forces an exceptional square within the spanned seven-face, since otherwise the exact argument applies there. That face has 672 squares. Conditional on its unordered axes and the root, at most one of the 21 possible choices of the missing pair can realize the prescribed five retained and two missing statuses. This bounds the unconditional probability of the tree by \(32\delta\), also for diffuse nonuniform weights by exchangeability; dropping the other distinctness conditions in each of the 672 square tests recovers their ordinary iid expectation at a uniform translated root. Hölder's inequality and concavity of \(s^{1/5}(1-s)^{4/5}\) give the finite estimate
\[
 \big[(p^2-\alpha p)/2-a/8-40\alpha\big]_+^6
                 \le 2^{21}\,\delta\,p(1-p)^4.                   \tag{3}
\]
In particular if \(p\ge20\sqrt\alpha\), then \(\delta\ge 2^{-33}p^{11}\). Indeed this is immediate for \(a\ge p^2\); otherwise the bracket is at least \(p^2/4\). The preceding five-label certificate gives the better exponent nine at fixed positive limiting density. Equation (3) controls the finite threshold as well.

The executable checks the Boolean differences 4,343,040 times and the square dot products 2,350,080 times across the 1,154,112 rooted labelled five-dimensional tilings. It also checks the abstract word multiplicities, the distinct-representative test, all 1,024 labelled \(5\)-by-\(2\) incidence matrices for the seven-label embedding formula, and the supersaturation inequality on twelve dense rectangular matrices.
