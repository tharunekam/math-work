# Two marked square-legged rectangles from strong Diophantine pairs

The pair $a=324311/1827000,\ b=82215/61408$ produced two distinct marked rational 5×4 rectangles. Entrywise rational square roots and normalization are recoverable from `exotic-strong-ext-20000.seeds.json`. Their five nonnegative leg lengths after normalization are

| Registry ID | Five legs |
|---|---|
| 3586 | 0, 5622573919508, 10546988782005, 15441399593550, 144544326258150 |
| 3587 | 0, 166194639, 2277663570, 6546092800, 17977680000 |

Both have four distinct marked offsets. The preceding census contains 3,586 affine-square classes, and both pass the same deconfliction and exact square tests used for that census. The original 5×5 problem remains open in this packet.

## Conversion and scope

For positive rational $a_i$ in one squareclass $C$, and positive rational $b_j$ with $1+a_i b_j$ square, put $r_i=C/a_i,\ s_j=C b_j$. Then $r_i+s_j=(C/a_i)(1+a_i b_j)$ is square. Every $r_i$ is square, so a zero column can always be adjoined. When the $b_j$ also have squareclass $C$, each $s_j$ is square and a zero row can be adjoined. All entries become integer squares after multiplication by a common squared denominator. These constructions permit zero as a natural number.

A strong pair additionally has $1+a^2,1+b^2,1+ab$ square. Enumerate both leg ratios of every primitive Pythagorean triangle with Euclid parameters $1\le n<m\le H$, opposite parity and gcd 1. Group by squareclass and test all same-class pairs with $ab<1$, which selects one of simultaneous reciprocal pairs. The case $ab=1$ gives 2 and cannot be a rational square. The H=1300 run returned 23 pairs from 685,332 directed ratios. The H=3200 run returned 29 from 4,151,240.

For each retained pair, put $\rho=\sqrt{b/a}$ and test both orientations. A ratio $t$ with $1+t^2,1+(\rho t)^2$ square gives the joint neighbour $t^2/a$ in their squareclass. The full native triangles ran to H=20,000 for the first 23 pairs and H=30,000 for the six newly admitted ones. The exact induced graph tests and rational regular extensions used by the code yielded precisely the two recorded 5×4 rectangles. This is bounded generation of possible neighbours.

The four earlier zero-corner marked charts and these two new ones all have three known positive variable legs and four fixed positive legs. Given one fixed leg $a$, generate a trial leg $r=a/t$ for each primitive Pythagorean ratio $t$ and independently test all three other fixed legs. At H=30,000, the 24 directed choices together checked 364,766,148 ratios, recovered all 72 marked anchor/row pairs, and reached 10,303 exact GMP candidates after modular filtering. All exact hits were marked rows.

## Reciprocal graph

Let $P=\{p>0:1+p^2\text{ is a rational square}\}$. Each pair of members $p,q$ defines an edge from the reciprocal class of $pq$ to that of $p/q$. All four corresponding cross products give a square after adding 1, and the two endpoint classes lie in one rational squareclass. A four-cycle with no unit gives a 5×5 by adjoining zeros. A four-cycle through the unit instead gives a 5×4. Repeated endpoints are resolved with exact reduced rational arithmetic. The finite global run at H=600 enumerated 2,666,799,996 unordered pairs with repetition from 73,031 primitive directions modulo reciprocation. It retained 2,261,131 vertices with at least two incidences, and 20,849 edges between these vertices. There was no cycle. A separate direct Python Fraction calculation at H=50 matched the native counts. Positive and negative abstract graph controls force every fingerprint into the same bucket. A further family of 104 selected squareclasses was checked at H=3600.

## Replay

Run from this directory with Python's module search path including `../../rational-fifth-row`. Extract `experiment-records.tar.gz` in the current directory. The receipts preserve normalized controls and hashes. Native code uses C++17, and GMP is used for the modular survivor checks.

```sh
export PYTHONPATH="$PWD/../../rational-fifth-row"
g++ -O3 -std=c++17 -I../asymmetric-cores exotic_strong_pairs.cpp -o strong
g++ -O3 -std=c++17 exotic_pyth.cpp -lgmpxx -lgmp -o directions
./strong 1300 > pair-1300.raw
./strong 3200 > pair-3200.raw
python exotic_strong_search.py --pairs pair-1300.raw --bin ./directions --height 20000 --out first
python exotic_strong_search.py --pairs pair-3200.raw --exclude-pairs pair-1300.raw --bin ./directions --height 30000 --out additional
g++ -O3 -std=c++17 pyth_product_cycle.cpp -o cycle
./cycle 600 2048 > replay-600.raw
g++ -O3 -std=c++17 pyth_orbit_controls.cpp -o controls
./controls 1
./controls 0
g++ -O3 -std=c++17 pyth_extend_grid.cpp -lgmpxx -lgmp -o extend
python pyth_extend_grid.py --charts zero-corner-charts.json --binary ./extend --height 30000 --out marked
```

The listing order of a native unordered map may vary by toolchain. Compare the exact pair values, marked rectangles and mathematical counts when replaying on another platform.

Classical sources include A. Dujella, M. Kazalicki and V. Petričević, *D(n)-quintuples with square elements* ([paper](https://web.math.pmf.unizg.hr/~vpetrice/radovi/D0-quintuples.pdf)), and John Leech's work on products and quotients of Pythagorean ratios in *Computers in Number Theory* ([proceedings](https://www.chilton-computing.org.uk/acl/pdfs/computers_in_number_theory.pdf)).
