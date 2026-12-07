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

## The even words below length five

At lengths two and four, vanishing of the coordinate sum requires equal numbers of plus and minus signs. Each such balanced word gives a four-clique. In length two take four distinct basis vectors. In length four take $v_i=e_{a_i}+e_{b_i}$ for $i=1,2,3,4$ on eight distinct coordinates with $a_i<b_i$. Three choices suffice for $v_i-v_j$, $i<j$.

| Relative positions of the four support pairs | Signed differences |
|---|---|
| $a_1<b_1<a_2<b_2<a_3<b_3<a_4<b_4$ | $++--$ |
| $a_1<a_2<a_3<a_4<b_1<b_2<b_3<b_4$ | $+-+-$ |
| $a_1<a_2<a_3<a_4<b_4<b_3<b_2<b_1$ | $+--+$ |

Changing the sign of a word preserves its direction layer. The three cases therefore exhaust the six balanced length-four words. On an ordered basis with at least eight positions, the classification of all 62 nonempty words of lengths one through five is complete. Eight balanced even words contain four-cliques. The six signed length-five words in the first table and its sign reversal are exactly the four-clique-free layers with a projective face. The remaining 48 have no projective face and require precisely two edge colours to separate their affine triangles. Thus five is the least possible support size without an odd-length restriction.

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

For the position-two word orient each edge positively and take its initial values on the first three support coordinates. For a triple $(a,p,q)$ give the edge colour $p\in\mathbb F_3$, except that it receives a fourth colour $\star$ precisely when $p=a+1$ and $q\ne a$. All additions below are ternary.

To check a transitive triangle use the support description above. Write $a,p,q,s,h$ also for the initial values on the five relevant coordinates. The smaller-middle summand starts on $(a,p,q)$, the larger on $(p,q,s)$, and their sum on $(a,s,h)$. There are two orders of adding the summands.

* **Smaller then larger.** The three input triples to the rule are $(a,p,q)$, $(p-1,q+1,s+1)$ and $(a,s,h)$. Equal ordinary colours would imply $p=q+1=s$, forcing the second colour to be $\star$. If all three colours were $\star$, the first two give $p=a+1$, $q\ne a$ and $q+1=p$, a contradiction.
* **Larger then smaller.** The three triples are $(p,q,s)$, $(a,p+1,q-1)$ and $(a,s,h)$. Equal ordinary colours would imply $q=p+1=s$, forcing the first colour to be $\star$. If all three colours were $\star$, the first two give $q=p+1$, $p=a$ and $q-1\ne a$, again a contradiction.

On an affine generator line the step on the first three entries is $(1,-1,1)$. The three second entries are distinct, and the equality of the second entry with the first plus one holds only once. Neither an ordinary colour nor $\star$ can colour the whole line. Order reversal gives the same four-colour bound for the position-four word. The accompanying verifier enumerates all 486 possible unordered record triples independently and checks the closed-form rule. This upper bound applies to arbitrary edge colourings. The minimum over all such colourings remains undetermined here.

For each of the other 36 signed words of lengths one, three and five, every Cayley triangle is an affine generator line: a noncollinear triangle would give a face on its three directions. Every edge belongs to exactly one such line. Choosing one distinguished edge per line and assigning it the first colour, with its other two edges the second colour, separates every triangle. On any basis large enough for one generator this optimum is two.

The position-three word has a different edge-colouring threshold. On an infinite ordinal basis every finite palette forces a monochromatic triangle, while countably many colours suffice. The lower bound uses the ordered product of ultrafilters on finite gap words. [Finite-palette proof](FiveWordFiniteRamsey.md)

## Cardinal colouring and an independent finite check

A colouring of the directions colours the five-subsets of the basis. Erdős–Rado gives $\beth_4(\lambda)^+\longrightarrow(\lambda^+)^5_\lambda$. Seven indices of one five-subset colour contain the corresponding face from the table. [Keisler, Theorem 1.2](https://ndl.ethernet.edu.et/bitstream/123456789/20918/1/1834.pdf#page=42)

For the Cayley edge cover, orient edges using any well-order of the **vertices**. Record both endpoint coefficient words and the finite relation of equal basis indices across their support positions. There are countably many records. In a monochromatic triangle the three endpoint words coincide and the three pair relations coincide. For any pair $(i,j)$ in the common relation, its equalities on all three vertex pairs imply that positions $i,j$ of the middle vertex denote the same coordinate, so $i=j$. Removing the common diagonal positions leaves pairwise disjoint supports of equal size $k$, with equal coefficients on all removed coordinates. Every edge difference would then have even support $2k$, contradicting support five.

For an independent finite check translate a candidate four-clique to contain zero. Its six Hamming distances sum to thirty. Every active coordinate distinguishes at least three unordered pairs of vertices, so their union of supports has size at most ten. Increasingly embed these coordinates in ten slots. For each negative position the link of zero has $2\binom{10}{5}=504$ vertices. Test all $\binom{504}{2}$ differences for membership in the generators and intersect the two neighbour sets of each link edge. For negative positions one through five the link edge counts are 252, 2,412, 972, 2,412, 252. Every link has zero triangles. The accompanying Python verifier also checks the three support equations directly.

## Optimality among rules using the five starting coordinates

For the word with its unique negative in position two, consider a rule which reads the five initial coordinate values of an edge oriented in the positive direction. There are 243 possible inputs. A three-colour rule would assign one of three colours to each input. The six ordered sums of positive generators supported on seven positions, all their ternary translations, and the affine lines give 10,251 unordered triples of inputs. Every triple must use at least two colours. The resulting finite constraints are inconsistent. The fourth-position case follows by reversing the basis order on the finite configuration. The four-colour formula above attains the optimum in this class. It remains possible that a colouring using other information about an edge could use fewer colours.

The standard-library verifier builds the 31,726-clause formula, fixes the colour of the all-zero input by renaming colours, and checks 560 resolution-by-unit-propagation additions ending with the empty clause. Run `python flank_five_trit_optimum.py full-five-3.lrat`. The script and proof trace are in the worker experiments directory. The same regenerated formula and trace also passed `lrat-check` independently.
