# Testing finite-support abelian Cayley graphs by disjoint supports

Let D be a countable abelian group, I a well-ordered basis index set, and A the direct sum D⁽ᴵ⁾. Fix a symmetric connection set S⊂A excluding zero. Write X for its undirected Cayley graph. A cover of a graph here means a colouring of its edges by natural numbers that avoids monochromatic triangles.

## An exact reduction

For a finite word σ of nonzero elements of D, let Hσ have as vertices the vectors in A whose coefficients, read in increasing support order, are σ. An edge pq of Hσ requires disjoint supports and p−q∈S.

**Theorem.** X admits a cover if and only if every Hσ admits a cover.

Restriction gives the forward implication, since Hσ is a subgraph. For the converse choose a cover dσ for each Hσ and fix a well-order of A to orient edges in increasing order. For a vertex x let W(x) be its coefficient word and write x₁<⋯<xₘ for its support positions. Give an ordered edge x<y a preliminary colour consisting of W(x), W(y) and the finite relation R(x,y) of all (i,j) such that xᵢ=yⱼ. Only countably many colours occur.

If W(x)=W(y) and every element of R(x,y) is diagonal, remove all common support positions from each vector, obtaining p and q. These have disjoint supports and the same coefficient word σ; the removed summands are identical on the two sides, so p−q=x−y∈S. Append dσ(pq) to the preliminary colour. In all other cases append a fixed symbol.

Suppose x<y<z formed a monochromatic triangle. The three preliminary colours agree, so all three words agree and all three relations are one R. If (i,j)∈R, then xᵢ=yⱼ, xᵢ=zⱼ and yᵢ=zⱼ. Hence yᵢ=yⱼ, so i=j. Each diagonal position in R denotes one common coordinate of all three vertices. Removing precisely these coordinates from each vertex leaves three distinct vectors of one common word σ. Their supports are pairwise disjoint, all three differences lie in S and their three Hσ edge colours coincide. This contradicts the choice of dσ.

The proof is unchanged for an infinite palette τ with |D|≤τ. For a fixed basis, some single word σ must therefore carry any obstruction to a countable cover. If S consists of directions of support size 2k, the only Hσ containing edges have word length k. For D=ℤ/3 this leaves at most 2^k graphs on k-subsets, whose adjacency predicates can still depend on all actual indices. Directions of odd support alone always admit a cover.

## Testing signed multiplicities after arbitrary taggings

Now take D=ℤ/3 and assign any binary real t(i) to each index i∈I. For s∈S compare the finite multiset of t(i) at coordinates of coefficient +1 with the multiset at coordinates of coefficient −1. Retain s only when these multisets are equal. This defines a symmetric connection set T. Then Cay(A,S) has a cover if and only if Cay(A,T) has one. In particular, the discarded directions alone always admit a cover.

To see this use the preliminary colouring above on the edges of Cay(A,S∖T) and additionally record the least n for which the plus and minus multisets of length-n tag prefixes differ in the direction of the edge. Such an n exists, since some finite prefix distinguishes the finitely many distinct infinite tags in that direction. Also record, for each of the two ordered endpoint words, the sequence of tag prefixes of length n in support order. The extra information takes only countably many values. At a monochromatic triangle the root deletion proof now gives three disjoint petals that agree in both coefficients and tag prefixes position by position. For the difference of any two petals each position adds one plus and one minus entry of the same n-prefix, whatever its common coefficient sign. This contradicts the defining condition at n. Covers on the retained and discarded edge sets can be combined using disjoint palettes.

A constant tagging forces literal equality of the numbers of positive and negative coordinates. Countably many chosen taggings can be combined into one by identifying a countable sequence of binary reals with one binary real. Both tests apply in every coordinate system in which the group is presented as a direct sum of copies of ℤ/3.

## A transitive example of arbitrarily large vertex chromatic number

Take D=ℤ/3 and S to be the positive and negative of e_i+e_j+e_k for every three-element subset of I. The Cayley graph is K₄-free, its vertex chromatic number can exceed any prescribed infinite λ, and every edge lies in exactly one triangle. A two-colouring of its edges avoids monochromatic triangles.

Indeed write a triangle as three directed generators whose sum is zero. If their signs agree, each used coordinate occurs three times, so all three supports coincide. If the signs are mixed, multiply by −1 if necessary to give two plus signs. At any coordinate the difference between its positive and negative occurrences is between −1 and 2 and is zero modulo three, hence zero as an integer. Summing over all coordinates would give 3=0 in the integers, a contradiction. Thus every triangle is one affine line with three points. Every edge determines exactly one such line, ruling out a four-clique. In each line at its least support coordinate the endpoint coefficients range through all three residues. Mark an edge when neither endpoint has coefficient 0 at that coordinate. Exactly one edge in each triangle is marked. Since triangles occur when |I|≥3, the optimum number of colours is two.

For i<j let vᵢⱼ=e_i−e_j. When i<j<k the difference vᵢⱼ−vⱼₖ equals e_i+e_j+e_k in characteristic three. This embeds the shift graph as a subgraph. For |I|>2^λ the shift graph requires more than λ vertex colours, as proved in [TransitiveCounterexample.md](TransitiveCounterexample.md). Thus the Cayley example has arbitrarily large vertex chromatic number even with a uniform two-colour edge cover. The coefficient-sum homomorphism into ℤ/3 annihilates every generator in this example. The signed-multiplicity test detects them all.

The reduction and its illustrations are paper proofs. Arbitrary S can encode arbitrary index-dependent graph relations already in words of length one, so the reduction alone leaves the Erdős 595 existence question open.
