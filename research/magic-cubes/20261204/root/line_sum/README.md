# An independent construction in the original semi-magic coordinates

Choose three distinct positive rational roots a,b,c with a³+b³+c³=D.
A second point on the Fermat curve u³+v³=D−a³ supplies a column through a.
The same construction through b gives e³+h³=D−b³. The missing cells in the
two lower rows have forced cubes F=D−u³−e³ and K=D−v³−h³. The last column
automatically has sum D, since F+K=D−c³. An actual square requires both
forced values to be positive rational cubes and all nine roots to be
globally distinct. This fixes one original row, not an additive-strip
direction. See the separate fixed-row finiteness theorem.

## Catalog and general multiples

For the 25 values of D listed in review.json, catalog.cpp enumerates
primitive positive solutions A³+B³+C³=Dq³ with A<B<C and all four
coordinates at most 2500. Pair sums A³+B³ are sorted and queried for
Dq³−C³, with a necessary local prefilter. The file catalog2500.tsv
contains all 4601 resulting rows. Every identity, gcd and ordering
was verified directly, with exhaustiveness checked by a different
triple enumeration through height 49. No height is imposed on forced
lower cells. Joining one catalog row to two catalog columns gives the
exact single-cube and two-cube tests in join2500.json.

The multiples.cpp program keeps one catalog row and varies two of the
columns using independent multiples 2 through 24 of their corresponding
original Fermat points. Both pair orientations are tested; changing the
overall order of the last two rows is redundant. At good reduction primes
the program tests both forced cube values. When a column has a pole or the
specialized chart is not usable, the prime is skipped for that candidate.
All 13,803 planted cyclic Latin grids passed the modular conditions. All
14,603,574 proposed non-control orientations failed a necessary local
test. This is a finite generator bound; the forced two cells have no
height restriction.

## A fixed row with three complete elliptic groups

The selected positive row has line sum one:

    a=71/288, b=59/96, c=131/144.

The three cube-free column-curve parameters are 23529961, 679357, and
737893, with scales 1/288, 1/96, and 1/144. Their ranks are 4, 4, 2.
The exact 3-isogeny upper bounds and independent finite-reduction lower
bounds (mod-five determinants 2,1,1) are in review.json. For each group
eclib certified saturation at respective index bounds 20,24,3, with no
index change and no incomplete primes. The complete rational bases
are in selected_groups.json. All torsion groups are trivial.

For each choice of two bounded columns, product.py builds their exact
coefficient vectors and checks necessary finite reductions of the remaining
column in its *entire* rational group's image. There is no coefficient bound
on the remaining column. At good primes with integral model and unit scale,
affine points with nonzero abscissa give both finite roots. At O and x=0
both cube-root coordinate functions have poles; these reductions of the
unbounded axis cannot give the finite units or finite residues forced by
two integral bounded columns. For either bounded column at a boundary
point, the whole prime imposes no restriction. All 180 planted local
Latin controls passed. The original positive complementary pair is the
first basis point up to sign on each curve, so coefficient vectors 0
and ±e₁ give no globally distinct completion and are omitted.

| Bounded curves | Coefficient bounds | Remaining group | Ordered vector pairs |
| --- | --- | --- | ---: |
| rank 4, rank 4 | 5, 5 | full rank 2 | 214,271,044 |
| first rank 4, rank 2 | 5, 40 | full other rank 4 | 95,996,004 |
| second rank 4, rank 2 | 5, 40 | full other rank 4 | 95,996,004 |

The 406,263,052 tests are summed across these three overlapping experiment
regions, not a count of distinct rational full grids. Each run left only
two orientations under 30 primes. All six were reconstructed exactly:
they use the ubiquitous signed cancellation columns (a,−a,1) and repeat
entries. None meets the exact full target. Each JSON records both
coefficient vectors, radicands and reconstructed signed grid.

## Reproduction

Compile catalog.cpp and multiples.cpp with C++20 and optimization.
Run the catalog at 2500 with the D list from review.json. Run join.py
on the resulting TSV, and multiples.cpp with that TSV and bound 24.
Run selected_axes.py on the TSV and the emitted selected_axes.gp with
PARI 2.17.2. For saturation pass selected_sat.gp through PARI, then
pass selected_sat.in through the archived elliptic/saturate_known.cpp
using eclib 20250122. Run product.py with arguments (0,1,5,5,30),
(0,2,5,40,30), and (1,2,5,40,30); then run review.py with the TSV.
The scripts rely on NumPy, SymPy and the archived exact root witness
gate. These are ordinary search receipts, not upstream Lean acceptance.
