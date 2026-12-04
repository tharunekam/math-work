# 119 verified positive semi-magic near-squares with eight distinct cube roots

All nine integer entries in each listed grid are positive and distinct,
and each row and column has the same total. Exactly eight entries are
cubes; the ninth is a specified positive noncube. No full solution or
priority claim for these examples is made.

## Finding the seeds in original semi-magic coordinates

sum_atlas.cpp exhausts all 4,863,601 primitive positive pairs x<y≤4000,
grouping them by the cube-free part of x³+y³. It retains the 5,146
classes having at least two different projective representations and
their 10,379 pairs. The factorization uses (x+y)(x²−xy+y²); their only
possible common prime is 3, where x²−xy+y² has valuation one if
3 divides x+y. This gives the documented carry in extracting the cube.
verify_atlas.py independently checks every reported cube class, every
sum identity, primitiveness, uniqueness, and the full small range ≤75.

A directed alternative at a positive integer vertex b consists of a
neighbor a and a pair u,v with u³+v³=a³+b³, not the original pair.
The atlas rescales a second representation by the exact rational cube
factor. With two alternatives at b and different neighbors a,c, put
(a,b,c) in the top row. These alternatives fix two columns through c
and a. The third column then has two forced entries. Both are checked
as scaled positive cubes; no height cutoff is applied to them. Global
swapping of the two lower rows permits fixing the orientation of one
pair, leaving both relative orientations. The construction covers any
primitive top row of height ≤B with two such alternatives whose source
and replacement ordered pair ratios have primitive height ≤4000.
Choices of a different common vertex or symmetry may overlap.

For B=60000 the calculation tests 28,953,886 orientations; both forced
entries are positive in 19,142,117 cases. The 2,366 cases in which both
are genuine positive cubes each have only six distinct roots. The
separate one-cube gate detects 327 presentations of eight distinct cube
roots and one distinct positive noncube. They give 119 different
primitive unordered root sets; the log stores one exact grid per set.
An independent exhaustive reconstruction of all layouts from each eight-root set found exactly one orbit under row/column permutations and transpose for each set; the explicit coordinate permutation conjugates those symmetries to the additive symmetries (see w14_cubic_trace/after10/line_sum_review). The smaller B=12000 run contributes 86 such sets and is included in
the larger run, not added to it. The search recovers Boyer's published
near-square four times before deduplication. verify_atlas.py confirms
all 119 six-line totals and positive, distinct noncube ninth entries
independently in arbitrary-precision arithmetic. Input SHA-256:
0aceb0d57d632b2e6a86ff8be3a472d804f5d63277ceb7c3a9025c0e139a93e2.

One recorded grid uses row roots (682,51,165), (72,678,214),
and (162,*,675). Each line of cubed values totals 321839344. The star
has value 10040941, strictly between 215³ and 216³. The five statements
needed to understand it (six line equalities, positivity, global
distinctness, the eight explicit cubes and the noncube hole) are
checked by ../CubeEightNear.lean, not inferred from the search.

## Trying whole replacement columns

The checked coordinate change sends a semimagic square to the additive
form. In each of 238 oriented choices (the 119 stored grids and their
transposes), the two full rows determine a positive difference K.
All three columns give points P on U³+V³=K with U=upper, V=−lower.
Replace the entire incomplete column by a new point; its last missing
value is lower³ plus the fixed third-row offset. near_axis.py tested
every integer combination of the three known P with coefficients from
−21 through 21, or 18,922,666 presentations. The two old full columns
are positive controls. After exact reconstruction the only positive
completed grids have a repeated column; the identity is not affine.
The smaller box is nested. Certificates give all primes, intermediate
survivor counts, and exact classifications, not an exhaustion of Q.

All three-point generated subgroup ranks are exact: 124 oriented axes
have rank three, 114 have rank two. near_seed_ranks.py certifies lower
bounds by independent reduction homomorphisms modulo a common prime
and upper bounds by exact characteristic-zero relations if needed.
These need not be full elliptic ranks. Pooling the 238 axes leaves
124 distinct ordinary cube classes. A complementary atlas tests all
17,099,411 primitive pairs with positive coordinates through 7500 for
both sum and difference membership in those chosen classes. New lower
bounds from the enlarged sets strictly exceed the original three-point
rank on 74 axes. A further bounded search on independent directions
and signed offsets in those 74 axes covered 8,331,946 presentations;
no full solution. near_pool_bases.json records the modular minors and
3-Selmer upper bounds. near_sat.gp, .in and .log demonstrate nine
complete bases: seven of rank four and two of rank five (parameters
1423214 and 13367906). In each eclib saturation returned success with
index change one, no incomplete primes, and the global index cap shown.
The separate near_full_box.py search uses their full coordinate bases,
with finite coefficient bounds; its receipt specifies the exact volume.

All proposed full rational witnesses must still pass the general
verifier and unchanged official checker. These calculations do not put
the full problem in a submission-ready state.

For an independent two-column search directly in the original coordinates,
near_original_join.py uses each of the two complete rows and then the
two complete rows after transposition: 476 marked row choices. On the
two columns not containing the hole, the original top pair and the
alternative pair supply two elliptic generators independently per
column. Both forced last cubes are checked, and their height is
unrestricted. With coefficients through six on all four generators,
13,116,656 eligible combinations were evaluated after excluding exact
poles and repetitions of the top pair, with no full witness. All search
counts describe the indicated parameter boxes; they are not counts of
distinct rational grids. See near_original_join6.json.
