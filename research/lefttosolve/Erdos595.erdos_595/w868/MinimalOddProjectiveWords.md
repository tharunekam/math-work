# Minimal odd support for a ternary projective face

Fix a linearly ordered basis of a direct sum of copies of the ternary field. A word in the signs $+$ and $-$ specifies a vector on each increasing support of the word’s length, using coefficients $1$ and $-1$ in order. Its projective direction is its one-dimensional linear span. A face is a collinear triple of distinct selected directions. Two group elements are adjacent in the Cayley graph when their difference is a selected vector or its negative.

**Theorem.** Among words of odd length at most five, the following are exactly the words that give a projective face over a sufficiently large ordered basis, up to changing every sign.

| Word | Negative position | Two summands and their sum, by zero-based support |
|---|---:|---|
| $+-+++$ | 2 | $01234+12356=03456$ |
| $++-++$ | 3 | $01234+23456=01356$ |
| $+++-+$ | 4 | $23456+01345=01236$ |

Reversing the seven indices of the first row gives the third. All three Cayley graphs are four-clique-free. For every infinite cardinal $\lambda$, a basis of size $\beth_4(\lambda)^+$ gives projective chromatic number greater than $\lambda$, while a countable edge colouring of the Cayley graph avoids monochromatic triangles.

## Which words can have a face?

Call the representative on a support positive, irrespective of its individual coefficients. Three positives of the same word can sum to zero only when all three vectors coincide. At their first differing index, all nonzero entries have the same next word symbol because the preceding coordinates agree. Exactly one or two entries contribute and their sum is nonzero modulo three. Consequently a projective face, after permuting the directions and choosing the sign of the dependence, requires three positives with $A+B=C$.

The coordinate-sum functional forces the common word sum to vanish modulo three. No length-one word qualifies. At length three only constant words qualify. After sign normalization they have only positive entries, so $A+B=C$ permits no overlap and cannot preserve support length. At length five there must be four plus signs and one minus sign, up to changing all signs.

Write $m(A)$ for the negative coordinate. In $A+B=C$ lift the coefficients individually to the integers $-1,0,1$. Each vector has lifted sum three, so the discrepancies in $A+B-C$ sum to three. The only local discrepancies are $+3$ where two positives give the negative of $C$, and $-3$ where two negatives give a positive. At most one positive discrepancy can occur. Hence there is exactly one and no negative discrepancy. The negative coordinates of the two summands must cancel positives of the other operand. Thus $p=m(A),q=m(B),s=m(C)$ are distinct. The summands share just $p,q,s$. Their two private positive pairs $P,Q$ are disjoint, and the positives of $C$ are $P\cup Q$. If the negative is the first coordinate of each word, $p$ being in the support of $B$ forces $q<p$, while $q$ being in the support of $A$ forces $p<q$. The last-coordinate case follows by reversal. The table supplies the three remaining cases.

The calculation also excludes every other positive odd word length with exactly one negative. The integer discrepancy is $n-2$, a multiple of three and at most three. Thus $n=5$.

## Excluding four-cliques without a computation

Four clique vertices in a ternary affine plane require all four projective directions. Omitting a direction partitions the plane into three independent parallel lines. Yet the sum of the four support sizes of any linear plane is divisible by three. Every active coordinate functional vanishes on one of the four directions and is nonzero on the other three. Four directions of support size five would give twenty. Therefore a four-clique cannot have a collinear triple of vertices.

Orient every edge in its positive vector direction. A directed triangle would give three positives summing to zero. Their equality would make its vertices collinear. Thus the orientation on any hypothetical four-clique is transitive. Its three successive positive edges $U,V,T$ would have positive sums
$$
W=U+V,\qquad Y=V+T,\qquad Z=U+Y=W+T.
$$

**Negative in position two.** For $A+B=C$ interchange the operands so $p=m(A)<q=m(B)$. Since $p$ is already below $q$ in the support of $B$, the other shared coordinate $s$ must exceed $q$. One member $a$ of $P$ is below $p$. That supplies the one positive of $C$ below $s$, so the other three members of $P\cup Q$ exceed $s$. The ordered coordinates of $A$ are $(a,p,q,s,b)$ and the first three of $B$ are $(p,q,s)$. Hence $m(C)$ exceeds both operand middles and the first coordinate of $C$ is below both. A summand’s partner middle can take only two values, its first support coordinate when the partner middle is smaller, or its third when larger.

Apply this to the two partners $V,Y$ of $U$. Their middles differ since $Y=V+T$ gives $m(Y)>m(V)$. Thus $m(V)<m(U)<m(Y)$. From $U+Y=Z$, the first coordinate of $Y$ is $m(U)>m(V)$. But $Y=V+T$ forces that first coordinate below $m(V)$. This contradiction also handles position four by reversal.

**Negative in position three.** For $p<q$ we have $P<p<s<q<Q$, where comparison with a pair applies to both its members. Indeed, if $s<p$, then $A$ has only one private positive below $p$, while $B$ has none below $q$, leaving at most one positive of $C$ below $s$. If $q<s$, both private positives of $A$ are below $p$, and at least one private positive of $B$ is below $q$, giving at least three below $s$. Hence $p<s<q$, and the two positives below each operand’s middle put the private pairs as asserted. The middle of $C$ lies between the operand middles, and each operand’s middle is an extreme support coordinate of the other.

Write $p,q,r,s,t$ for the middles of $U,V,T,W,Y$. The distinct middles $q,t$ of the partners of $U$ are its opposite extremes. Similarly $q,s$ are the opposite extremes of $T$. If $q<p$, these facts and the sum relations give $p<t<r<s<p$. Indeed $q,t$ surround $p$, $t$ lies between $q,r$, $q,s$ surround $r$, and $s$ lies between $q,p$. If $p<q$, all inequalities reverse. Both cases are impossible.

## Finite palettes distinguish the three surviving words

For the position-two word orient each edge by its positive vector. Record the values of its initial endpoint at support positions two, three and four. There are 27 records. A monochromatic affine generator line is impossible because its three initial entries at the negative position run through all ternary values.

For a transitive triangle use $A+B=C$ with $p=m(A)<q=m(B)$ as before. Suppose its three records are the same $(t_2,t_3,t_4)$. If its consecutive edges add $A$ first and $B$ second, comparison with the $C$ edge at coordinate $s$ gives $t_4=t_2$. At $q$ the second edge starts with $t_2=t_3+1$. At $s$ it starts with $t_3=t_4+1$. This requires $2=0$. If the consecutive edges add $B$ first and $A$ second, the $B,C$ edges give $t_3=t_2$ at $s$, whereas the $A$ edge gives $t_3=t_2-1$ at $q$. Both cases are impossible. Reversal handles the position-four word.

Four colours already suffice using the initial endpoint values on the **first three** support coordinates. Number their triples by $t_1+3t_2+9t_3$. Read this table starting at zero.

    0 0 0 1 0 1 2 1 2 0 0 0 3 3 1 0 2 2 2 1 3 3 3 1 2 3 2

For an explicit verification, let $a,p,q,s,h$ now denote the ternary initial values on the five specified coordinates: the smaller-middle summand starts on coordinates $(a,p,q)$, the larger on $(p,q,s)$, and the sum on $(a,s,h)$, with $h$ the first of its three private tail coordinates. In the order smaller then larger, look up the entries for $(a,p,q)$, $(p-1,q+1,s+1)$ and $(a,s,h)$. In the opposite order, look up $(p,q,s)$, $(a,p+1,q-1)$ and $(a,s,h)$. Every one of the $2\cdot 3^5$ tests has unequal colours among the three. On an affine line the step on the first three values is $(1,-1,1)$, and all 27 tests likewise pass. An independent enumeration of all seven-coordinate backgrounds for the six possible ordered support pairs gives 486 distinct unordered record triples after affine lines are included. The companion verifier checks the table on every triple. The exact minimum over arbitrary edge colourings of the flanking word graphs remains undetermined here.

For each of the other 36 signed words of lengths one, three and five, every Cayley triangle is an affine generator line: a noncollinear triangle would give a face on its three directions. Every edge belongs to exactly one such line. Choosing one distinguished edge per line and assigning it the first colour, with its other two edges the second colour, separates every triangle. On any basis large enough for one generator this optimum is two.

The position-three word has a different edge-colouring threshold. On an infinite ordinal basis every finite palette forces a monochromatic triangle, while countably many colours suffice. The lower bound uses the ordered product of ultrafilters on finite gap words. [Finite-palette proof](FiveWordFiniteRamsey.md)

## Cardinal colouring and an independent finite check

A colouring of the directions colours the five-subsets of the basis. Erdős–Rado gives $\beth_4(\lambda)^+\longrightarrow(\lambda^+)^5_\lambda$. Seven indices of one five-subset colour contain the corresponding face from the table. [Keisler, Theorem 1.2](https://ndl.ethernet.edu.et/bitstream/123456789/20918/1/1834.pdf#page=42)

For the Cayley edge cover, orient edges using any well-order of the **vertices**. Record both endpoint coefficient words and the finite relation of equal basis indices across their support positions. There are countably many records. In a monochromatic triangle the three endpoint words coincide and the three pair relations coincide. For any pair $(i,j)$ in the common relation, its equalities on all three vertex pairs imply that positions $i,j$ of the middle vertex denote the same coordinate, so $i=j$. Removing the common diagonal positions leaves pairwise disjoint supports of equal size $k$, with equal coefficients on all removed coordinates. Every edge difference would then have even support $2k$, contradicting support five.

For an independent finite check translate a candidate four-clique to contain zero. Its six Hamming distances sum to thirty. Every active coordinate distinguishes at least three unordered pairs of vertices, so their union of supports has size at most ten. Increasingly embed these coordinates in ten slots. For each negative position the link of zero has $2\binom{10}{5}=504$ vertices. Test all $\binom{504}{2}$ differences for membership in the generators and intersect the two neighbour sets of each link edge. For negative positions one through five the link edge counts are 252, 2,412, 972, 2,412, 252. Every link has zero triangles. The accompanying Python verifier also checks the three support equations directly.
