# Physical extension check at five and six large lines

For every rank-four and rank-five census representative, the verifier tries all 4,096 subsets of the twelve actual sites. It tests the size, pairwise intersection and loss restrictions directly. For each permitted new line, it constructs a permutation of twelve sites which fixes every old line and carries the new line to a stored witness. It then composes with the witness's column permutation and checks incidence equality with the stored child. It also checks that every recorded mask and every listed model is reached.

| New lines | Parents | Raw masks tested | Permitted extensions | Stored extension witnesses | Distinct resulting models |
| --- | ---: | ---: | ---: | ---: | ---: |
| 5 | 223 | 913,408 | 14,739 | 2,466 | 1,034 |
| 6 | 1,034 | 4,235,264 | 37,496 | 12,568 | 4,823 |

The rank-five checker regenerates all 223 preceding representatives with the original enumerator. The rank-six checker compares its entire ordered predecessor table to the rank-five output. The adjacent JSON gives distinct counts by new-line size, maximum witness multiplicities and both serialized input digests. This is a finite computational check. The indexed Lean transition and coverage declarations have a separate native check.

From the root of a checkout of this working repository, set `src=research/lefttosolve/Erdos19.erdos_19/support-twelve-census-induction/sources` and `here=research/lefttosolve/Erdos19.erdos_19/five-six-physical-extensions`. Reproduce the entire table with Node.js and Python 3.

```sh
node "$here/verify-physical-ranks.mjs" "$src" "$here" > /tmp/erdos19-five-six-physical.json
diff -u "$here/physical-ranks.json" /tmp/erdos19-five-six-physical.json
```
