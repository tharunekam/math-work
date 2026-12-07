# Every finite edge palette fails on the five-coordinate Cayley graph

Let X be the Cayley graph on F₃⁽ᴺ⁾ whose connection directions are the signed instances of (++−++) on five increasing coordinates. **Every finite edge colouring of X contains a monochromatic triangle.** The countable avoiding colouring in [ProjectiveConverseCounterexample.md](ProjectiveConverseCounterexample.md) is therefore sharp. The lower bound already holds on a countable ordered basis and carries to every infinite ordinal by restricting to its first ω coordinates.

The proof uses ordinary ultrafilters on finite words. No countably complete ultrafilter or large cardinal is used.

## Three edges encoded by six gaps

Write S for the free monoid on the two letters a=0 and b=2, interpreted as ternary coordinate values. For six finite gap words h₀,…,h₅ in S, form an edge by placing its five special positions in order with precisely these gaps before, between and after them. At the special positions the initial endpoint has ternary entries (2,1,0,0,2); the terminal endpoint is obtained by adding (1,1,2,1,1). All other entries come from the gaps and are common to both endpoints. Pad every finite coordinate string with zeros to obtain a vertex in the direct sum. For a fixed finite edge colouring, let C(h₀,…,h₅) be the colour of this edge.

Next use eight finite gap words g₀,…,g₇ and seven special positions. Place the initial entries (2,1,0,0,2,0,2) at the special positions in a vertex x. Add the positive generator U on positions 1,2,3,4,5 and the positive generator V on positions 3,4,5,6,7. Their sum W=U+V is the positive generator on positions 1,2,4,6,7. The triangle has vertices x, x+U, x+W. Reading its three edges in the positive direction gives the same five initial entries (2,1,0,0,2) at their own special positions. Their colours are C applied to the following three six-gap lists. Juxtaposition here is concatenation of words, including the indicated single letters.

| Edge | Its six gaps |
|---|---|
| x to x+U | g₀, g₁, g₂, g₃, g₄, g₅ a g₆ b g₇ |
| x+U to x+W | g₀ a g₁ b g₂, g₃, g₄, g₅, g₆, g₇ |
| x to x+W | g₀, g₁, g₂ a g₃, g₄ b g₅, g₆, g₇ |

It suffices to make the three displayed values of C equal.

## Choosing the gaps

Use the usual ordered product of ultrafilters: a set belongs to p⊗q when for p-many x its section belongs to q. Pushing p⊗q forward by concatenation yields the ultrafilter product pq on βS. This product is associative. The compact right-topological semigroup βS has a minimal idempotent e. Its minimal left and right ideals βS e and e βS meet in a group H with identity e. Their intersection equals e βS e: elements of the intersection are left- and right-fixed by e, and any epe lies in both ideals. In particular eae and ebe, with a,b interpreted as principal ultrafilters, are invertible in H. [Hindman, Theorem 1.1](https://nhindman.us/research/chains.pdf) · [Hindman and Strauss, structure of minimal ideals](https://nhindman.us/research/leftidealspost.pdf) · [Strauss, the semigroup βS](https://people.dm.unipi.it/dinasso/ultracombinatorics/strauss.pdf)

Take A=(eae)⁻¹ and B=(ebe)⁻¹ in H. Put the ordered product ultrafilter with factors

(e, A, B, A, B, A, B, e)

on the eight master gaps. In every row of the table, the six expressions group consecutive disjoint blocks of the master variables, in their original order. The pushforward of an ordered product by such a block map is the ordered product of the block pushforwards. This follows by expanding the nested ultrafilter quantifiers and grouping the consecutive quantifiers for each block; the blocks do not share or reorder any variables. Each block pushforward under concatenation is its indicated product in βS.

All three six-gap lists induce exactly the same ultrafilter on S⁶, namely e⊗A⊗B⊗A⊗B⊗e. The only nontrivial block computations are

* A a B b e = A(eae)B(ebe)e = e;
* e a A b B = (eae)A(ebe)B = e;
* B a A = B(eae)A = B;
* B b A = B(ebe)A = A.

The equalities insert e next to elements of H, where e is the identity. One colour class of the finite colouring C belongs to this common ultrafilter. Each of its three preimages in S⁸ belongs to the master ultrafilter. Their finite intersection is nonempty and supplies eight actual finite words giving a monochromatic triangle.

For every positive integer r there is consequently a finite N such that the graph with exactly the same rule on F₃ᴺ forces a monochromatic triangle in r colours. Otherwise every finite set of triangle constraints in the countable graph would admit an avoiding r-colouring, since all its vertices have finite support. Compactness of the product of finite colour sets would give an avoiding colouring of X. The four-clique exclusion transfers to each finite N by restriction.

The finite-partition step does not extend to countable palettes. Any countably complete ultrafilter on S concentrates on one word length ℓ. The product of two such ultrafilters concentrates on the sum of their lengths. Already the absorption equation B = B a A would require ℓ(B)=ℓ(B)+1+ℓ(A). Thus there cannot be countably complete replacements for the required gaps, even if the alphabet of finite words is enlarged. The construction does not supply a solution in countably many colours.
