# No augmentable fifteen-point 272-edge graph can have at most 21 nonfork holes

Every ordinary link of every 273-edge tetrahedron-free fifteen-vertex graph has independence number at most six. This was tested on all 23,712 unconditional ordinary representatives. Direct enumeration considered 1,220,693,760 seven-element subsets across 355,680 ordinary links. A separate independent-set recursion produced no set of size seven. A six-clique cover was found for each link; the verifier replayed all 5,055,035 within-clique pair incidences against the ordinary triples.

Suppose a 272-edge ordinary graph H is augmentable to a tetrahedron-free 273-edge K and A is an admissible orientation of H. The previous arc-repair lemma gives an orientation B⊆A of K with at most one arc removed. Every B-row is an independent set in the corresponding K-link, so its size is at most six. Restoring the single arc can increase the number of outgoing forks by at most the old B outdegree, hence by at most six. With one fewer ordinary edge, H must have at least 27+1−6=22 holes, using the sharp 273-edge minimum of 27. No lower bound on the arc count is needed. Equivalently, every E272 graph admitting at most 21 holes is inclusion-maximal. In a sixteen-point 334-edge, 89-arc template every maximum E272 fifteen-point deletion is therefore saturated.

This excludes all 6,473,376 choices of a single ordinary edge to delete from the complete E273 roster. Removing one edge can increase the link independence number by at most one. The independent sensitivity search therefore checks for an independent set in the restored 273-link of size at least seven with a possible extra destination whose only obstruction is the deleted edge.

## Certificate and reproduction

The binary certificate contains six unsigned 16-bit little-endian masks for each vertex, in ordinary input order and then vertex order. Empty blocks have mask zero. Every block gives a clique in the ordinary link, the blocks are disjoint, and their union is every vertex except the source. Decompress covers.bin.gz to recover the file whose SHA-256 is given in receipt.json.

```sh
python verify.py ordinary273.txt --save-covers replay.bin.gz > replay.json
cmp replay.json receipt.json
cmp replay.bin.gz covers.bin.gz
```

The generic Lean helper relates the integer hole count to arc insertion, derives the row bound from a link colouring, and transfers a verified lower bound on augmented holes to its predecessor. The finite roster bounds are independently certified by the native output and the prior sharp-hole packet. The formal transfer helper is a candidate pending a pinned kernel receipt.
