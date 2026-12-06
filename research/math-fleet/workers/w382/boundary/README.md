# Crossing progressions for two halves of size 22

Number the sites 0 through 89. For a left mask, mark each right site that completes an increasing progression from three occupied left sites. All marked sites lie in the first 22 right positions. A subset-sum transform counts right words whose first 22 positions avoid every mark. Reflection gives the same necessary test at the other boundary.

The 265,779-word catalogue gives 70,638,476,841 ordered pairs. Exactly 348 left words have any forward-compatible partner. There are 4,110 forward-compatible pairs in total. Every one has an explicit progression consisting of one left point and three right points. Each row of witness22.tsv gives its start and positive common difference in original coordinates. The checker verifies all four bits and the half boundaries directly. It also checks population, internal freedom, distinctness, reflection closure and the catalogue digest.

Run from the worker directory with Node 20 or later.

```sh
node boundary/pair22.mjs census/population22.u64le output
diff boundary/pair22.json output/pair22.json
diff boundary/exception22.txt output/exception22.txt
diff boundary/witness22.tsv output/witness22.tsv
```

This is an exhaustive numerical exclusion for the stored catalogue. Its Lean certification requires both the complete width-45 catalogue theorem and a proof of the crossing exclusion. The accepted canonical Lean theorem currently gives upper bound 46 and a 40-point witness.
