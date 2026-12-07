# Five points in the central six sites on a 96-site interval

A 43-point four-term-progression-free subset of sites 0 through 95 would contain at most four points on sites 45 through 50. This rules out the entire case of five central points at every possible outer population.

The complete 90-site catalogue gives 483,420 placements of a 40-point window and three further points. The complete 93-site catalogue gives 168 placements of a 42-point window and one further point. Each placement has a physical progression. Hence all six-site pairs complementary to a 90-window hold at least four points in total, and all three-site complements of a 93-window hold at least two. The 94- and 95-site upper bounds force at least one point in each corresponding complement. The 95 bound in particular forces both endpoints. Exhausting the two six-bit end masks leaves 89 ordered pairs or 49 reflection classes. There are 53 of populations (4,4), 16 each of (4,5) and (5,4), and 4 of (5,5).

Five selected points in the central six must have mask 55 or 59. They are reflections. Orient the board so the larger of the two outer 45-site populations is on the left. It has size 19 through 24. For each allowed outer head, generate the even and odd parts of the left half separately. Append the three prescribed middle bits in each parity lane, discard internal progressions, and join under all remaining odd-step clauses on the 51 physical sites. A clause with no required mark in the fixed parity lane applies before the join starts. An empty opposite-side requirement excludes the whole candidate set when its fixed-side requirement is met.

For each compatible right end, the remaining right half has 22 near and 17 far undecided sites. The prescribed six end sites enter the exact far-capacity calculation. The complete physical search uses the same deletion proof as [the width-95 certificate](https://github.com/tharunekam/math-work/commit/4e823eb5d432c424bf16dba405a349010209d471).

| Central mask | Eligible assignments | Near nodes | Residuals | Physical candidates |
|---:|---:|---:|---:|---:|
| 55 | 613,888 | 973,852 | 28 | 0 |
| 59 | 1,290,026 | 1,823,046 | 22 | 0 |

For the equal 19+19 outer populations, a separate computation generates both compatible half lists in reflected coordinates. Their sizes are 136,241 and 64,742. Of 8,820,514,822 raw pairs, 8,437,773,803 meet the joint end pattern restriction. Every progression on the interval either lies in an outer half and the centre or meets both outer halves. The latter are tested by an independent bitset join, which eliminates all pairs at 8,915 trie nodes. Zero surviving 43-point boards occur. Reversal covers the other central orientation.

Use `node centre96.cjs windows` for the boundary reductions, `node centre96.cjs join` for the independent 19+19 join, and `node centre96.cjs 55` or `node centre96.cjs 59` for each exhaustive middle-mask replay. The numerical interval extremum was previously tabulated by Fausto A. C. Cariboni in [OEIS A003003](https://oeis.org/A003003). This run supplies an independent native proof for the stated central population.
