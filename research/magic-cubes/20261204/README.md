# Nine distinct positive cubes: active full-problem research

Exact target: `MagicSquares.exists_semi_magic_square_cubes`.

Find nine globally distinct positive integer cubes in a 3×3 array with equal
row and column sums, or prove that no such array exists. Diagonals do not enter
the condition. The full problem remains open in this checkpoint.

## Ownership and publication

- Owner: `tharunekam`, ChatGPT research lead.
- Public claim: https://github.com/tharunekam/math-work/issues/57
- Site: https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes
- Confirmed site PLAN note: 1163361.
- Isolated branch: `research/math-fleet/cube-square-20261204`.
- This branch does not modify the active w06 worker or its MSE69180 work.
- MO485909 remains in its existing signed submission; it is not refiled here.

The historical €1,000 offer is Main Enigma 3 in
https://plus.maths.org/os/latestnews/may-aug10/magic/index . Current payment terms
have not been reconfirmed. The source statement is also described by Boyer at
https://www.primepuzzles.net/puzzles/puzz_412.htm .

## Exact reduction used for discovery

An additive cube grid is a matrix of rational roots `r[i,j]` with
`r[i,j]^3 = A[i]+B[j]`. Reindexing with
`m[i,j] = r[i+j,i+2*j]^3` (indices modulo 3) produces a semi-magic square.
Conversely, the equal-line-sum equations of a 3×3 semi-magic square give this
additive form after the inverse reindexing. Sorting both spectra makes the
minimum occur in a corner. Dividing every root by that positive corner root
normalizes it to 1.

The computational graph has vertices the reduced fractions `x=a/b>1` with
`a,b<=H`. Two vertices are adjacent precisely when `x^3+y^3-1` is a rational cube.
A four-cycle with all nine resulting roots distinct gives a full solution.
Completed interior roots have no height bound. Clearing their denominators and
the reindexing produces an integer witness, checked independently by Python.

## Current numerical evidence

| H | Vertices | Exact edges | Four-cycles | Independent check |
|---|---:|---:|---:|---|
| 25 | 199 | 6 | 0 | Full Fraction enumeration without modular filters |
| 200 | 12,231 | 127 | 0 | All 74,792,565 pairs checked separately using integer cube lookup |
| 1000 | 304,191 | 1,195 | 0 | Every edge verified with Fraction arithmetic; generator reviewed independently |

These are bounded exclusions for the four normalized axis-root fractions.
They are not a proof of the unrestricted problem. The H=3000 run is in progress.

## Disjoint mathematical work

- `algebra/`: nonlinear rational families, Reznick's quadratic-form identities,
  and proposed exclusions of degree-one and degree-two parametrizations.
- `elliptic/`: moving-gap Mordell-curve constructions and exact completion tests.
- `structure/`: independent structural results and independent numerical review.
- `root/`: rational-height search, exact witness conversion, integration.

The elementary no-line obstruction and full-rank root-matrix result have
independent ordinary-mathematical reviews. The proposed no-conic theorem still
requires a full independent review of the use of Reznick's classification.
No auxiliary theorem is counted as a solution of the root, and no Lean or
official-checker acceptance is claimed for this new problem.

Relevant primary paper: Bruce Reznick, *Equal sums of two cubes of binary
quadratic forms*, https://arxiv.org/abs/2002.00888 .

## Reproducible computation

```
g++ -O3 -std=c++20 -fopenmp root/rational_graph.cpp -o /tmp/rational_graph
/tmp/rational_graph 1000 root/edges-1000.tsv 4
python3 root/verify_graph.py root/edges-1000.tsv --height 1000
```

The C++ program uses necessary residue tests, followed by exact 128-bit cube
tests. Its floating-point cube-root estimate is corrected with exact integers.
The separate Python audit uses arbitrary-precision integers and Fraction.
Any discovered candidate must pass all positivity, global-distinctness,
row-sum and column-sum checks, then the unchanged pinned Lean checker.
