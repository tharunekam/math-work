# Many extremal covered square-free colorings in power-of-four dimensions

For each power of four $n\ge16$, there are $\exp(\Omega(\sqrt n))$
distinct classes under cube automorphisms of square-free edge sets that
meet every square and have $(n+\sqrt n)2^{n-2}$ edges. The construction
below attains the covered-square upper bound. In dimension 16 it gives
at least 15 classes. Every representative is regular, and 14 of the 15
explicit examples have squares containing exactly two adjacent retained
edges.

Write the two edge colors as signs. A square has a *changing parallel
pair* if its two edges in some direction have different signs. A square
with one or three positive edges has exactly one changing parallel pair.
A square with two adjacent positive edges has two. With zero, four, or
two opposite positive edges it has none.

## Which homogeneous products work

Take an outer signing $O$ on $Q_a$ and an inner signing $U$ on $Q_b$,
where $a,b\ge1$. View a vertex of $Q_{ab}$ as $a$ blocks $x_i$, each of
$b$ bits, and let $y_i$ be the parity of $x_i$. In direction $(i,j)$ use
the sign $O_i(y)U_j(x_i)$. This gives undirected edge signs since both
factors are invariant under their own coordinate flip. Within a block,
the four outer signs agree. A covered square-free inner signing
therefore gives a covered square-free product on every within-block face.

On a cross-block square the two parallel outer pairs are multiplied
by individual signs $u,v$. Odd outer squares remain odd, while
adjacent-two outer squares remain adjacent-two. An opposite-two
outer square has constant parallel pairs of opposite signs $s,-s$.
It becomes full if $(u,v)=(s,-s)$ and empty if $(u,v)=(-s,s)$.
Any inner sign that occurs can be prescribed at either block parity
since the endpoints of one edge have opposite parities. The two blocks
are independent choices. Thus, for a covered square-free outer signing
and a nonconstant covered square-free inner signing, the product is
square-free exactly when the outer has no opposite-two square. In that
case the product is also covered. The exceptional constant inner
factor is possible only for $b=1$ and yields the outer signing or its
color complement.

## Twisting one or more blocks

Let $O$ and $U$ have only odd squares and have constant signed degrees
$\sqrt a$ and $\sqrt b$. In block $i$ choose a translation vector
$s_i\in Q_b$. Put
\[
 c_i(y)=\operatorname{parity}(y_{-i})
          \mathbin{\mathrm{xor}} \mathbf 1_{\{O_i(y)=-1\}} .
\]
The variable $c_i$ ignores $y_i$. It stays fixed across a transverse
outer edge where $O_i$ changes sign, and changes across one where
$O_i$ stays fixed. Either convention for the two labels gives the same
argument. Set
\[
 X_{ij}(x)=O_i(y)\,U_j(x_i\mathbin{\mathrm{xor}} c_i(y)s_i).
\]
Within a block, the translation is fixed and every square stays odd.
Across two blocks, the unique changing outer parallel pair keeps its
translation label. Its two inner signs therefore agree, and that
parallel pair still changes. Every square of the resulting graph is
covered, square-free and free of opposite-only pairs. The signed sum
in block $i$ is $\sqrt b\,O_i(y)$. Every vertex has signed degree
$\sqrt{ab}$, so the ordinary edge count is $(ab+\sqrt{ab})2^{ab-2}$.

## A cube-isomorphism invariant

Use the four-cube signing with positive mask 0xe7dbe77e in the order
of increasing direction and then increasing lower endpoint. Each
direction is negative at two antipodal contexts in the transverse
three-cube. All 16 vertices have ordinary degree three, and each of
the 24 squares has three positive edges. For every ordered pair of
distinct axes, precisely half its squares change in the first
direction. These statements can also be checked directly from the mask.

The ordinary homogeneous tensor powers of this signing give regular
odd signings in every power-of-four dimension. The ordered-pair
half-frequency persists. For a pair within one block it follows from
the inner factor: every inner face occurs equally often. For a pair in
different blocks it follows from the outer factor because each outer
face has equally many lifts and the inner multipliers are fixed on each
parallel pair.

For one of the twisted products above, write $p_{ij}$ for the fraction
of direction-$j$ inner edges on which translation by $s_i$ changes the
sign. For a pair $(i,j),(k,l)$ of distinct outer blocks, exactly the
fraction
\[
 \frac{p_{ij}+p_{kl}}2
\]
of its squares are adjacent-two. To see this, half of the outer
squares change in block $i$ and half in block $k$. The other block
switches its translation label. A second changing pair appears
exactly when its two inner edge signs differ. Conditional on the
outer square, root each lifted face at the vertex with fixed parities
in both moving blocks. For either prescribed block parity, a uniformly
chosen vertex enumerates the inner edges of a specified direction
exactly once. This justifies the same $p_{ij}$ on both parity
classes. Pairs in the same block have only odd faces.

For $b=4$, translations by masks 0, 1, and 3 yield respectively
0, 3, and 4 directions with $p_{ij}=1/2$; in all remaining directions
$p_{ij}=0$. Indeed the two negative contexts in a row are an antipodal
pair in $Q_3$. Translation fixes this pair or sends it to a disjoint
pair. Call the half-frequency directions active.

More generally, take $b=4^m$. Group the last tensor stage of the inner
factor into elementary four-coordinate blocks. Translate selected
elementary blocks by mask 3. The parity of each elementary block
stays fixed, so its outer sign stays fixed. All four axes in each
selected elementary block are active and all the others are inactive.
Consequently each block of the full graph can have any active count
in $\{0,4,\ldots,b\}$.

The graph on the final $ab$ axes that joins a pair when half of its
squares are adjacent-two is invariant under cube automorphisms. It is
complete multipartite on the active directions, with one part for each
outer block containing an active direction. Every inactive direction
is isolated. If there are at least two nonempty parts, this invariant
recovers their sizes. It also suffices to know the total number $A$ of
adjacent-two faces. If $L$ is the total number of active axes and $n=ab$,
the frequency formula above gives
\[
 A=2^{n-2}\frac{(n-b)L}{4}.
\]
In particular, when there is at most one nonempty part, its size is
recovered as well, provided $a\ge2$. It follows that distinct histograms
of active counts in the $a$ outer blocks give different classes under
cube automorphisms.

There are $\binom{a+b/4}{b/4}$ histograms using the $b/4+1$ counts
$0,4,\ldots,b$. For $n=4^j$ take $a=4^{\lceil j/2\rceil}$ and
$b=4^{\lfloor j/2\rfloor}$. Then $a\ge b/4$ and
$\binom{a+b/4}{b/4}\ge 2^{b/4}\ge2^{\sqrt n/8}$ for $j\ge2$.
For $b=4$ the additional active count 3 improves the lower bound
to $\binom{a+2}{2}$. In particular it gives 15 classes at $a=b=4$.
The construction with all blocks inactive is the standard odd-square
example. All other histograms have a positive adjacent-two count.

Run the following from the directory containing the program.

~~~sh
python3 -B covered_tensor_twists.py
~~~

The replay checks all 81 ordered choices of shifts in $Q_{16}$. For
each choice it verifies every edge has consistent endpoint signs,
every vertex has degree ten, each direction has 20,480 edges, and
all 1,966,080 square patterns have a changing parallel pair. The
adjacent-two totals and the numbers of half-density direction pairs
give 15 distinct invariant values.

## Limits of the directional lattice certificate in other square dimensions

For $n=t^2$, $t\ge3$ not a power of two, let $B=2^{n-2}$ and
$k_i=e_i-B$, where $e_i$ is the number of retained edges in direction
$i$. The necessary inequality $\sum_i(k_i)_+^2\le B^2$ forbids
$\sum k_i=tB$, as equality would force each $k_i=B/t$. The integer
ball allows $\sum k_i=tB-1$: distribute this integer as equally as
possible over the $n$ coordinates. Their squared norm is at most
$(tB-1)^2/n+n/4\le B^2$, since $2B/t-1/t^2\ge t^2/4$.
The coordinates lie between zero and $B$. Thus the lattice certificate
alone gives exactly a one-edge strictness gap. Additional structure
would be needed to increase that gap for covered graphs.

For a regular covered graph with positive constant signed degree $r$,
one such further identity is
$r k_i=B-A_i$, where $A_i$ counts opposite-two squares using direction
$i$. Sum $X_i\sum_j X_j$ over all vertices. The diagonal term is $2^n$;
each alternating square contributes minus four, and every other square
contributes zero. Since $\sum X_i=4k_i$, the identity follows.

Bialostocki's covered upper bound and Brass, Harborth and Nienborg's
power-of-four construction are summarized by Conlon. Wang's Proposition
5.4 gives a larger strictness gap for fully frustrated signings; §6
separately treats the covered two-color problem. The full text of
Bialostocki's original article was unavailable in this search, so
historical priority for the general covered equality criterion remains
unverified. [Bialostocki, 1983](https://combinatorialpress.com/ars/vol16a/) · [Brass, Harborth and Nienborg, 1995](https://doi.org/10.1002/jgt.3190190104) · [Conlon, 2010](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r111/pdf/) · [Wang, 2026](https://arxiv.org/abs/2611.14906)
