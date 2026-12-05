# Fully maximal six-colour templates

The 41,138 rows in `six-colour-maximal-representatives.tsv` give one representative per orbit under permutations of the six colours. The second column is the exact labelled orbit size. Their sum is 29,099,574. Word bits are zero-indexed in lexicographic order of triples with replacement from 0 through 5, omitting monochromatic words. Bit zero is 001. Every mask fits in 50 bits.

A forbidden tetrahedron is a multiset of four colours all of whose three-position subwords are present. A template is fully inclusion-maximal when adding any absent nonmonochromatic word creates a tetrahedron. Monochromatic words always create a tetrahedron by themselves. Every free template extends to at least one fully maximal template on the same six colours. For nonnegative vertex weights, including more words increases or preserves the homogeneous cubic. Thus checking an upper bound for the representative set checks all six-colour templates once invariance under permutations has been applied.

## Reproduction

Use Node.js 20 or later. Both programs are standalone and use built-in modules. The first generates the TSV and the second verifies its contents by an independent enumeration.

```sh
node enumerate-six.js six-colour-maximal-representatives.tsv
node verify-six.js six-colour-maximal-representatives.tsv
```

The first program partitions 14,348,907 orientations of the fifteen unordered repeated-word pairs into 21,480 orbits. For each orientation, it computes minimal hitting sets of the fully available ordinary tetrahedra, retains completions that block every missing repeated arc, and divides by the exact orientation stabilizer. A missing arc i→j is blocked precisely when either j→i is already present or some admitted distinct face ijk accompanies the existing arc i→k.

The independent program first enumerates the 964 isomorphism classes of tetrahedron-free ordinary triple families on six vertices. These account for 477,965 labelled ordinary families. It then enumerates maximal independent sets of the graph of incompatible directed arcs, discards any family that leaves a distinct word addable, and compares the result to the published TSV by all 720 permutations on raw word masks. It checks every labelled multiplicity and the bijection between the enumerations. The archive supplies a complete combinatorial census for six colours. Numerical or Lean bounds on the weighted cubic are separate results.
