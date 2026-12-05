# Mixed torsion and the sharp support factor four

Let $A$ be a finite subset of an arbitrary abelian group, $n=|A|$, with no equal triple sums on six distinct elements. Let $S$ comprise the sums of three distinct elements. For each unsigned nonzero difference choose an orientation $h$ and let $m_h$ count **unordered** pairs of that difference. Use the rich classes with $m_h\ge16$. The formula of [WeakTripleTwinStability.md](WeakTripleTwinStability.md) generalizes to
\[
 0\le \binom n3-|S|-
 \sum_{\substack{h\ {\rm rich}\\2h\ne0}}
      \left[\binom{m_h}2(n-2m_h)+4\binom{m_h}3\right]
 -\sum_{\substack{h\ {\rm rich}\\2h=0}}
      \left[2\binom{m_h}2(n-2m_h)+6\binom{m_h}3\right]
 \le145n^2.                                                     \tag{1}
\]
In particular $\binom n3\le4|S|+580n^2$ without any torsion hypothesis, and the leading constant four is sharp. In finite groups of order $Q$ this implies $n\le(24Q)^{1/3}+3483$ by expanding the binomial coefficient. The constants in the quadratic or additive error terms are deliberately coarse.

## Matching and counting conventions

If $2h\ne0$, every vertex is incident to at most two edges of unsigned difference $h$. If $2h$ were an old difference, two $h$-edges disjoint from its endpoints and from one another would yield a forbidden equality by adding their shifts. Hence a rich class has no $2h$ old difference and is a matching. If $2h=0$, the $h$-edges are already a matching, since the sole possible partner of $x$ is $x+h$. In either case a rich class cannot have $3h=0$: choosing three of its disjoint pairs, their three starting elements and three ending elements would have equal sums. Distinct rich unsigned classes have disjoint supports by the same two-oriented-edge proof in the torsion-free companion: at a common endpoint $x$, the other endpoints $b,c$ are distinct, and two fresh matching edges of signed differences $b-x,c-x$ complete a six-distinct equality.

Orient an order-two matching edge arbitrarily; all other rich classes use a consistent orientation of $h$. For each triple record the underlying fiber multiset and, within each rich class, the number of high endpoints modulo the order of $h$ (ordinary counting suffices for infinite order). This determines the sum. When $2h=0$, with two different $h$ fibers and an outside vertex the four sheet assignments give two parity values; with three different $h$ fibers the eight assignments give two parity values. These are the losses two and six in (1). For the other rich classes the order is greater than three or infinite, giving the previous losses one and four. Repeated underlying fibers again have fixed low and high choices.

## Error from additional pair exchanges

Every pair sum of multiplicity at least three contributes to at most $9n^2/2$ potentially exceptional triples in total by the nine-class vertex incidence bound, valid in any abelian group. Consider the collection of four-element supports of sums with exactly two different unordered pair representations. Distinct supports cannot meet in precisely one vertex, by cancellation. The support alone may now give up to three different equal-sum pairings and hence colors.

For fixed vertices $x,y$ the support codegree is at most $1+2m_{y-x}$. A same-side occurrence comes from at most one alternate pair of the same sum. For opposite sides the two remaining points must realize a prescribed signed difference; each unordered pair has at most two orientations, including the order-two case. In a support with no rich difference each of its vertices therefore lies in at most $3(1+2\cdot15)=93$ such supports in the full family. There are at most $93n/4$ supports of this kind, and at most $279n/4$ corresponding two-representation pair-sum colors.

For each remaining two-representation color, if a rich-difference pair occurs across its equality, the two other terms form a second edge of the same rich class. The pair exchange preserves the canonical sheet counts; for order two it preserves sheet parity with either edge orientation. All other noncanonical colors contain a rich edge as a same-side pair and each such edge gives at most one color of multiplicity two. Thus there are at most $n/2$ more colors. The number of exceptional triples is at most
\[
          9n^2/2+2n(279n/4+n/2)=145n^2 .
\]
As before, every comparison between different canonical records reduces to a noncanonical pair exchange after canceling the shared vertex of its two triples. Counting exceptional triples proves (1).

## Sharpness and stability

The number of records is at least one fourth the number of triples by the preceding sheet-pattern count. For sharpness take independent vectors $e_1,\ldots,e_m$ in $\mathbb Z^m$ and the $2m$ points $(e_i,0),(e_i,1)$ in $\mathbb Z^m\times\mathbb Z/2$. Six distinct equal-sum entries would have to use three distinct common base fibers and complementary sheet assignments; the two parities disagree because three is odd. The restricted sum support is $2\binom m3+2m(m-1)$, so its ratio to $\binom{2m}3$ tends to $1/4$. Replacing the free group by a sufficiently large odd cyclic positional encoding gives the same examples in finite abelian groups.

Writing $p_h=2m_h/n$, the normalized loss for an order-two direction is $(6p_h^2-3p_h^3)/4$ at leading order, and for another direction is $(3p_h^2-p_h^3)/4$, with an overall $O(1/n)$ error. Since $\sum p_h\le1$, a ratio $|S|/\binom n3$ tending to $1/4$ forces $\max_h p_h\to1$: the loss divided by each $p_h>0$ is at most $3p_h(2-p_h)/4$, increasing to $3/4$. The dominant class must have order two since the other type has loss per unit mass at most $1/2$. Conversely one order-two matching covering $n-o(n)$ vertices gives ratio $1/4+o(1)$.
