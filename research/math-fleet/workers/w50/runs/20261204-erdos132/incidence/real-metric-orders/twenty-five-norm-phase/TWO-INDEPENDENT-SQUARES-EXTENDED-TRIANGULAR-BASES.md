# Two arbitrary new squares over the extended triangular palettes

Write H={1,3,4,7,9,12,13}. The exact two-variable proof from TWO-INDEPENDENT-SQUARES-TRIANGULAR-CORE.md also works after the five base enlargements below. In every case the two additional positive squares x<y are independent, distinct from each other and outside the enlarged base. For any physical family of groups exhausting the full palette, one submaximal hue has total frequency at most the sum of the group sizes. Thus stable F25 configurations whose cross lengths force one of these bases may add two further lengths of arbitrary positive real ratio.

| Extra fixed squares above H | Final number of colours | Curve systems | Distinct positive boxes | Thin x | Thin y | Clique bound for 9 | Clique bound for 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 16 | 10 | 9604 | 9288 | 9108 | 59 | 117 | 4 |
| 19 | 10 | 9604 | 9270 | 9095 | 70 | 104 | 1 |
| 21 | 10 | 9604 | 9268 | 9084 | 79 | 104 | 1 |
| 16, 19 | 11 | 14161 | 13659 | 13435 | 83 | 137 | 4 |
| 16, 21 | 11 | 14161 | 13657 | 13423 | 92 | 137 | 5 |

Across the five enlarged bases there are 57,134 systems and 55,142 distinct candidate boxes, counted separately per base. The figure for boxes in the preceding data commit's subject was transcribed incorrectly. The per-base counts in the JSON are correct.

To reproduce a row run `node two-independent-squares-triangular-core.mjs` with the extra fixed squares as successive integer arguments, e.g. `node two-independent-squares-triangular-core.mjs 16 21`. The signed Heron equation, integer Bernstein enclosures and clique construction are identical to the base proof. The program checks the old values alone admit no pin at squared radii 9 and 12 before enumerating the new equations. It only certifies the larger new square y as submaximal if its entire certified interval lies below the largest fixed base square. All five grades completed in V8. Native Lean verification of these enumerations is open.
