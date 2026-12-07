# The seven-destination bound on fifteen vertices is attained

The E273 ordinary representative of zero-based index 6 supplies a labelled example. Remove its ordinary triple {0,6,14}. The seven vertices in the supplied destination list are then independent in the link of centre 14. The family has 272 ordinary edges and contains no tetrahedron, as checked directly across all four-subsets. The order-fifteen marked upper bound therefore has exact maximum seven.

The complete E273 ordinary roster has 417 choices of a vertex and a seven-set whose link contains exactly one edge, in 257 of the 23,712 isomorphism classes. These 417 choices need not yield distinct isomorphism classes after deletion. At order fourteen the same search over all 34,458 E219 families has zero such choices. No seven-set was already independent in those E219 links either. Consequently any E218 graph obtained by deleting a triple from a tetrahedron-free E219 graph has maximum link independence at most six.

```sh
python verify.py ordinary219.txt.gz ordinary273.txt.gz > replay.json
cmp replay.json receipt.json
```

The explicit example includes the initial and resulting ordinary bit words in lexicographic order on triples. The Lean candidate checks directly that its symmetric ordinary predicate has 272 increasing triples, that every increasing quartet avoids a tetrahedron, and that its specified seven-set is independent. These pending kernel checks are separate from the completed native exhaustive scan.
