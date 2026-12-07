# Uncountably chromatic projective triples in a countably coverable K₄-free Cayley graph

**Theorem (ZFC).** For every infinite cardinal λ there is a set D of directions in a vector space over F₃ such that the collinear-triple hypergraph P(D) has chromatic number greater than λ, while the Cayley graph X_D is K₄-free and is a union of countably many triangle-free graphs.

In particular uncountable chromatic number of the projective triples is insufficient for Erdős 595 even when both projective configurations forbidden by four-clique-freeness are excluded. This settles the converse question posed in TernaryProjectiveReduction.md for arbitrary D. The original graph-existence problem remains open.

## The directions

Take an ordinal I of cardinality beth₄(λ)⁺, where beth₀(λ)=λ and each successor takes a power set. Work in A=F₃⁽ᴵ⁾ with its given ordered basis. For every a<b<c<d<e in I choose the positive representative e_a+e_b−e_c+e_d+e_e. Let D be the projective directions of these vectors and let the Cayley edges use both signs of every representative. In this note “positive” refers only to choosing the word (++−++). Its middle, denoted m(U), is the unique negative coordinate. Different five-sets give different directions.

A colouring of D with λ colours is a colouring of [I]⁵. The Erdős–Rado relation beth₄(λ)⁺→(λ⁺)⁵_λ supplies seven indices of one five-subset colour. On these coordinates in ascending order, consider the following positive vectors, writing only nonzero entries.

| Vector | Positive coordinates | Negative coordinate |
|---|---|---|
| U | 1, 2, 4, 5 | 3 |
| V | 3, 4, 6, 7 | 5 |
| W | 1, 2, 6, 7 | 4 |

They satisfy U+V=W in F₃⁷. The directions are distinct collinear projective points of the same colour. Thus χ(P(D))>λ. [Erdős–Rado partition theorem, Theorem 1.2 in Keisler's exposition](https://ndl.ethernet.edu.et/bitstream/123456789/20918/1/1834.pdf#page=42)

## The countable edge cover

Well-order A and orient its edges from the earlier endpoint to the later one. For an oriented edge (x,y), record the two finite coefficient words of x and y in increasing support order and the relation R(x,y) on their position numbers recording equal *actual* support coordinates. These records form a countable palette.

If x<y<z formed a triangle of one colour, all three words would agree, and the three pair relations would be one common R. If (i,j) belongs to R, then xᵢ=yⱼ, xᵢ=zⱼ and yᵢ=zⱼ, whence i=j because y has distinct support positions. Each common coordinate therefore has the same position and coefficient in all three vertices. Removing these common coordinates leaves three pairwise disjoint supports of equal size k. Their pairwise differences all have support size 2k. But every Cayley edge has support size five. This contradiction proves the cover.

## Sums of two positive representatives

Suppose U+V=W for three positive representatives. Write p=m(U), q=m(V), s=m(W). There are two disjoint pairs A₀,B₀ of coordinates, also disjoint from p,q,s, such that the positive supports satisfy

* U has positives A₀∪{q,s};
* V has positives B₀∪{p,s};
* W has positives A₀∪B₀.

To verify this, lift every coefficient individually to the integer −1, 0 or 1. The sum of lifted coefficients of each vector is 3. In the equation U+V=W the integer discrepancy is therefore 3. The only nonzero local discrepancies are +3 when two positives give a negative and −3 when two negatives give a positive. The first kind occurs at most once since W has only one negative. Hence there is exactly one +3 event (at s) and none of the other kind. Away from s each negative in U or V must cancel a positive of the other vector, since W has no remaining negative. This gives the distinct coordinates p,q. All remaining coordinates are the two private positives of each summand.

If p<q, then A₀<p<s<q<B₀, where a two-element set on the left or right of an index denotes two strict inequalities. In fact if s<p, the requirement of two positives below the middle of U leaves only one member of A₀ below p. The two positives s,p already lie below the middle q of V, leaving no B₀ below q. Hence at most one of W's positives is below s. If q<s, both members of A₀ are below p and at least one member of B₀ lies below q, giving at least three below s. Both alternatives violate W's middle rank. With p<s<q the same middle rank in U and V puts all of A₀ before p and all of B₀ after q. The case q<p follows by interchanging U,V.

We will use two consequences. First, m(W) lies strictly between m(U) and m(V). Second, each summand's middle is either the least or the greatest support coordinate of the other summand.

## Excluding four-cliques

A two-dimensional F₃-space has four projective directions. For each active basis coordinate its evaluation on this plane is a nonzero linear functional; it vanishes on exactly one of the four directions. Thus the sum of the four support sizes is three times the number of active coordinates. Four directions of size five would give 20, impossible. A four-clique in an affine plane would require all four directions: in the absence of one direction the three parallel cosets of its span are independent sets. This also excludes any four-clique containing a complete affine line.

On a purported four-clique orient each edge in its positive vector direction. In a directed 3-cycle the three positive differences sum to zero. Three vectors with the same ordered coefficient word can sum to zero only when they are identical. Indeed at their first differing coordinate the one or two nonzero entries must all equal the same next word coefficient, and their sum cannot vanish. Identical differences would give an affine line, already excluded. Thus the tournament on the four vertices contains no directed 3-cycle and is transitive.

Order those vertices as x₀,x₁,x₂,x₃ along the orientation. Put U=x₁−x₀, V=x₂−x₁, T=x₃−x₂, W=U+V, Y=V+T and Z=U+Y=W+T. All six vectors are positive representatives. The middles of V and Y are different, since m(Y) lies strictly between m(V) and m(T). Both m(V) and m(Y) are extreme support coordinates of U, using U+V=W and U+Y=Z. They are therefore its two opposite extremes, so m(U) lies strictly between m(V) and m(Y). Likewise m(T) lies strictly between m(V) and m(W), since T is a summand with V and W and m(W) is strictly between m(U) and m(V).

If m(V)<m(U), the four strict betweenness statements give m(V)<m(Y)<m(T)<m(W)<m(U)<m(Y), a contradiction. If m(U)<m(V), reverse these inequalities. This rules out every four-clique. In particular D also omits each rank-three projective tetrahedral configuration, since its six directions would directly give a four-clique.

The accompanying projective_word_test.py is a separate finite check. It enumerates the signs of the six differences at a four-clique translated to contain 0, then advances through the possible nonzero coordinate columns of its other three vertices. Each difference must spell the specified word up to its fixed sign. Its state consists of six counters from 0 through 5, and every step strictly advances at least one. For (++−++) it finds the displayed collinear pattern and no four-clique. The preceding proof of the theorem does not require that enumeration.

The second executable check `projective_five_packing.py` bounds the support union without a state search. The six pairs of a putative four-clique have total Hamming distance 30. Each active coordinate separates at least three pairs, so at most ten coordinates are active. Translate one vertex to zero, compress the active coordinates in increasing order, and pad with zero coordinates to reach ten. At zero the verifier builds the whole 504-vertex link and checks its 972 edges for a common neighbour. It finds none. The same run checks the projective face displayed above.
