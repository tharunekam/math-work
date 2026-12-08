# Common-anchor closure of the marked additive rectangles

The file `collective-new-shapes.json` contains 113 new four-by-five rational additive square rectangles, bringing the ordered catalogue to 3,769 inequivalent fixed five-label sets. Catalogue identity uses arbitrary additive translations and positive rational-square scaling of the five fixed labels. The standard-library verification checks all 75,380 marked cells and compares every potential affine coincidence by an exact rational-square test.

The 113 additions consist of one row from additional elliptic generators, one transpose from the five-prime search on the preceding 60 charts, 94 joint incidence constructions and 17 conic extensions. A fresh bounded fifth-row search checked 204,173,924 chart/candidate pairs, reached 30,561 exact square filters and recovered all 452 original rows. The first new chart reached reduced root denominator 1,000,000. The other 112 reached 100,000 in their recorded rational-square gauges. No original-root witness was found.

## Joining different charts along a common pair

Given two anchor row labels $a<b$, move them to $0,d$ by the positive rational-square scale $s=d/(b-a)$. Other rows become $s(r-a)$ and columns become $s(c+a)$. We take both orientations of every input. Gaps in the same positive rational squareclass share a gauge. Local valuation parities and unit Legendre symbols only select potential matches. An exact rational square test decides equality of classes.

In a given gauge each column $c$ has $c$ and $c+d$ rational squares. The remaining incidence test at row $t$ requires $t+c$ to be a rational square. For reduced fractions $t=u/v$ and $c=w/z$, the equivalent integer test is
$$uvz^2+wzv^2\ \text{is a nonnegative square}.$$
The C++ sieve defers a small prime whenever either rational denominator vanishes there, then verifies survivors with GMP integer square tests. Three additional rows complete the five-by-five exactly when their adjacency bitsets share five columns. Every qualifying triple must be a triangle in the graph joining pairs with at least five common columns. All such triangles are examined and every proposed witness is translated to natural inputs and checked in all 25 positions.

| Cumulative input construction | Gauges | Tested incidences | Exact square edges | New rectangles |
| --- | ---: | ---: | ---: | ---: |
| 3,656 charts and their first 243 partial fifth rows | 29,122 | 3,425,321 | 579,594 | Collection disabled |
| 3,658 charts, 291 partial rows, and 102,566 distinct three-square offsets | 29,129 | 76,553,145 | 2,658,650 | 94 |
| 3,752 charts and four additional conic parameters per existing column | 29,272 | 342,981,519 | 2,757,167 | 17 |

The stages overlap. In the second stage, an observed extra offset enters the row set for every old anchor pair on its source chart. In the transposed orientation it enters the column set for each pair where both observed sums are squares. In the last stage, each $c$ gives $v=\sqrt c+\sqrt{c+d}$. For $f\in\{2,1/2,3,1/3\}$, the extra candidate column is $(fv-d/(fv))^2/4$. Its sums with both anchors are squares. The searches also enumerated every three-row intersection having exactly four common columns, 37,279 and 37,538 occurrences respectively. The configured storage caps exceeded the number of new classes in both stages. The only triangle of row pairs having five common columns in each stage belongs to chart 1479. Four common columns and four partial columns are recorded in `collective-triangle.json`.

## Additional elliptic points

For each of 5,820 three-label elliptic presentations from the preceding denominator campaign, choose any two different additional points. Their enumerated reduced root denominators range up to 32,768. Take the first point with coefficient 1 or 2, the second with signed coefficient 1 or 2, and add zero or one of the four positive or negative marked points. This gives 84,100,032 vectors. The test includes the $X$ coordinate and the translate $lr/X$ where defined. Across those presentations all 23,145 distinct exact coordinates tested after the modular sieve recovered marked rows. Requiring one further square, then checking all five cells, supplied 223 distinct partial rows across the two choices of extra gap. A separate shifted four-dimensional marked search recovered further instances of those same partial rows. Merging with previous observations yielded chart 3656. The 46 five-prime-search partial rows on the preceding 60 charts supplied chart 3657. The two later partial rows on chart 3656 returned to known classes.

## Multiplicative span on each two-column conic

Take any two labels, with difference $d>0$, and write $v_i=\sqrt{x_i}+\sqrt{x_i+d}$ for the four known lower square entries. All ten pairs are used on every one of the 3,769 charts. For integer exponents form
$$v=v_0(v_0^2/d)^h(v_1/v_0)^a(v_2/v_0)^b(v_3/v_0)^c.$$
The lower square candidate is $(v-d/v)^2/4$. A prime field filter tests the remaining three columns only at primes where all quantities used as multiplicative divisors are units. Survivors are re-evaluated by exact rational exponentiation and square tests. The initial $|a|,|b|,|c|\le6$, $0\le h\le4$ box gave 414,024,650 vectors. Widening to bound 14 and depth 8, with that inner box excluded, added 7,858,968,040 vectors. The 150,760 initial and 2,991 outer exact coordinates all recovered marks of the source. The counts refer to presentation/coefficient vectors. Different vectors can produce the same rational coordinate.

## Reproduction

Current files in this directory import previously published helpers from `../../rational-fifth-row`. The three native programs below require C++17; the direct gap selector additionally uses Python SymPy for integer factorization. Source hashes and per-band input/stream digests are in the receipts. The exact two-column direct routine and subgroup routine are independently available in the sibling `asymmetric-cores` and `extra-point-lattice` directories.

```sh
export PYTHONPATH="$PWD/../../rational-fifth-row"
tar -xzf higher-frontier-records.tar.gz
tar -xzf collective-gap-records.tar.gz
python verify_collective_shapes.py .
g++ -O3 -std=c++17 gap_gauge_incidence.cpp -o gap -lgmpxx -lgmp
python collective_controls.py --binary ./gap --out replay-collective-controls.json
g++ -O3 -std=c++17 -I../extra-point-lattice mixed_pair_sieve.cpp -o pairs -lgmpxx -lgmp
python mixed_pair_controls.py --maps high-generators-4096.maps.json.gz --points high-generators-4096.points.json.gz high-generators-32768.points.json.gz --binary ./pairs --out replay-pair-controls.json
g++ -O3 -std=c++17 conic_unit_box.cpp -o units -lgmpxx -lgmp
python conic_unit_controls.py --binary ./units --out replay-unit-controls.json
```
