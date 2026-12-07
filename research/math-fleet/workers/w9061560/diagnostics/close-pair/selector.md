# Choosing the first unresolved point in a nearly blue progression

The original scalar splitter chooses the smallest unassigned point in a length-15 progression with precisely two unassigned points and thirteen blue points. If no such progression exists, it chooses the first unassigned point on the board. The fully formal case split permits any choice of point. Both the Boolean evaluator and its soundness lemma now use the same `pairPoint`.

Encode the board in base 16, using one digit per coordinate. For direction d, the product by 1 + 16^d + … + 16^(14d) counts each color in every length-15 progression of difference d. Every digit is at most 15, so there are no carries. Keep legal starts where the blue count is binary 1101 and the red count is zero. Multiplying those starting bits by the same polynomial counts how many selected progressions contain each coordinate, again at most 15. Union the four bits of that digit to test for nonzero, intersect with unassigned coordinates, and take the least remaining bit. A coordinate with a red mark is deleted at the start test and a blue coordinate is deleted at the end test. The two remaining coordinates are exactly the positions from the old `two15At`. The accumulator may return immediately when it reaches the least unassigned point on the board.

The committed pilot compares every selected inner point against the 15 original `two15At` masks in four actual guarded proof packets. It also compares both blue and red propagation with their independent dense counterparts at every round in those packets. A full run can be partitioned by its two last optional arguments. Generate `arithmetic-input.lean` using the already committed literal-natural/build.cjs.

```sh
node candidate-replay.cjs arithmetic-input.lean candidate.lean [partitions] [residue]
```

The branch data, 15 initial profile joins, 551 pairs, eight singleton proofs and the public registered theorem are byte-identical outside the new three helper definitions and the two replaced split selectors. The existing whole-file and case stock checks remain active on their previously recorded exact inputs.
