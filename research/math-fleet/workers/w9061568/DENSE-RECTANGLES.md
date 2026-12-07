# Rectangular arrays forced at every positive fourfold density

Let an arrangement of n distinct real projective lines have maximum intersection multiplicity four. Let t₄ count its fourfold vertices and set ρ=12t₄/n². Fix an integer s≥2. If nρˢ>3 binom(s,2)+2 binom(s,3), there are s row lines with no three concurrent and at least

    [nρˢ − 3 binom(s,2) − 2 binom(s,3)]/(2s+1)

column lines such that every row-column intersection is a fourfold vertex and all these marks are distinct. The row and column lines all belong to the original arrangement. The argument also applies to projective pseudolines.

In particular, a hypothetical sequence violating Erdős 101 at density δ>0 has five rows in general position and at least [n(12δ)⁵−50]/11 columns of fourfold marks. This is a linear number of columns even for an arbitrarily small fixed δ. The result gives the intersection multiplicities needed at the marks. The additional diagonal incidences used in the five-row rigidity theorem remain a separate condition.

## Counting common transversals

Make a simple graph on the arrangement lines, joining two exactly when they meet at a fourfold vertex. Every fourfold vertex contributes six different edges, and uniqueness of pairwise intersections makes the six-edge groups disjoint. The average degree is therefore 12t₄/n=ρn.

Choose s ordered row lines independently, uniformly, with replacement. For a potential column of graph degree d the probability of meeting all rows at fourfold vertices is (d/n)ˢ. Convexity of x↦xˢ gives expected common-neighbor count at least nρˢ. The probability of a repeated row is at most binom(s,2)/n. Given two distinct rows, at most two further arrangement lines pass through their intersection. Hence the probability of a concurrent triple of distinct selected rows is at most 2 binom(s,3)/n. Since every common-neighbor count is at most n, the expected contribution lost on these bad selections is at most binom(s,2)+2 binom(s,3). Some distinct row tuple without a concurrent triple therefore has at least nρˢ−binom(s,2)−2 binom(s,3) common neighbors. A common neighbor is different from all selected rows because the graph has no loops.

For each pair of rows remove all candidate columns through their mutual intersection. This costs at most two columns per pair. A remaining candidate has s distinct row marks. Two candidates may still have the same mark on one given row. At each mark there are four incident lines, including that row and the candidate itself, leaving at most two conflicting candidates. The conflict graph has maximum degree 2s. Repeatedly retain one column and discard it and its current neighbors. This retains at least a 1/(2s+1) fraction, proving the bound. Marks in different rows cannot coincide because all columns touching a two-row intersection were removed.

At each retained mark the other two incident lines are distinct from every retained row and column. For any one of these secondary lines its marked intersections occupy different rows and different columns, since two distinct projective lines meet only once. Thus the 2sm secondary incidences on an s-by-m array divide among at most n−s−m partial matchings of its rows and columns. For small fixed density the preceding lower bound on m alone does not force any prescribed diagonal pattern across the grid.

## Growing the number of rows

For a sequence with ρ≥ρ₀ where 0<ρ₀<1 is fixed, take s=⌊log(n)/(2 log(1/ρ₀))⌋ for sufficiently large n. Then nρˢ≥√n, and the polynomial loss in s is O((log n)³). The same extraction gives Ω_{ρ₀}(√n/log n) columns and Ω_{ρ₀}(log n) rows with no three concurrent. In a straight real realization of this array, any five chosen rows and five chosen columns must fail at least one of the diagonal collinearities of [ProjectiveFiveRows.lean](deletion/ProjectiveFiveRows.lean).

This deduction uses only common-neighbor averaging and the multiplicity cap. [PSEUDOLINE-EXAMPLE.md](PSEUDOLINE-EXAMPLE.md) gives positive-density examples even with widely separated fourfold vertices. The finite-prime-field examples in [TWO-CONICS.md](TWO-CONICS.md) attain limiting density 1/16. The rectangular extraction applies there as well; five nonconcurrent rows cannot satisfy all of the diagonal incidences because the five-row rigidity theorem holds over every field. [CLOSED-THREE-ROWS.md](CLOSED-THREE-ROWS.md) realizes complete reuse of both sets of secondary lines on three rows over the rationals, with the minimum 2m secondaries. [CUBE-ROWS.md](CUBE-ROWS.md) attains the same minimum on up to logarithmically many rows simultaneously, even when all three carrier classes meet identical marked sets on every row. For real lines the remaining issue is how to exploit the shared secondary lines across many such arrays. The existence of the rectangular mark array does not itself prove the registered sparsity statement.
