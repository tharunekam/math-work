# Checked finite diagnostics for full-direction normalization

All claims in this note concern exact finite graphs or the stated bounded
search. The unrestricted defect bound and Erdős 86 remain unproved.
`COORDINATE_MATCHING_EXCHANGES.md` gives the ordinary theory of the exact
weighted bipartite independent-set model.

## 1. What happens to the two earlier positive-defect Q6 witnesses

For each input and each direction, the optimizer exhaustively enumerates
all `2^16` subsets of one site parity class. It obtains both the maximum
cardinality/minimum-energy completion and the minimum-energy completion
at the original cardinality. A separate verifier rebuilds the links by
parallel-edge multiplicities, proves the former optimum with an integer
flow, and enumerates the opposite parity class for the latter optimum.
Every exported graph is directly checked using common neighbors.

| Input | A checked full-direction replacement | Result |
| --- | --- | --- |
| 124 edges, energy 1010, D=1 | Maximize direction 2, then minimize energy | 125 edges, energy 1016, D=-2 |
| Same 124-edge input | Keep its count in direction 2 and minimize energy | 124 edges, energy 996, D=-6 |
| 126 edges, energy 1034, D=1 | Minimize energy in direction 5 at its maximum count | 126 edges, energy 1030, D=-1 |

The 126-edge input is maximum-cardinality in every direction, but fails
the energy tie-breaker. Neither positive-defect witness survives the
full directional lexicographic condition.

Iterating strict full-direction improvements in a fixed order gives:

| Starting input | Final edges | Final energy | Final D |
| --- | ---: | ---: | ---: |
| 124-edge input | 124 | 990 | -9 |
| 126-edge input | 126 | 1028 | -2 |

Both terminal graphs are independently certified optimal in all six
directions. The process is local and order-dependent; the first terminal
graph having 124 edges does not contradict the separate 125-edge move
available from its original input.

Exact sources and receipts are `direction-witness-checks.json`,
`direction-witness-independent-receipt.json`,
`direction-normalized-124.json`, `direction-normalized-126.json`, and
`direction-normalization-checks.json`.

## 2. A small exact obstruction to individual directional nonpositivity

For direction i, let S be the retained sites, let C be its complement,
and let L and Z denote the base-cube edges whose two transverse edges
are respectively both retained and both missing. Put
`w(x)=a(x)+b(x)+1`, with a,b the two outside degrees. Since each base
site has n-1 neighbors,

\[
w(x)-n=d_L(x)-d_Z(x).
\]

For every legal S, independence in L gives

\[
Q_i:=\sum_x(2\mathbf1_S(x)-1)(w(x)-n)
=2\{e_Z(C)-e_L(C)-e_Z(S)\}=2D_i.
\tag{1}
\]

The inequality `Q_i<=0` does not follow from exact lexicographic
optimality in direction i. Here is an explicit Q4 example, supplied by
the root researcher and independently checked in this packet. The two
Q3 facets have vertices 0,...,7 and common edges

\[
L=\{02,04,13,15\}.
\]

The first facet additionally has edges `26,57,23,67`; the second
additionally has `46,37,45`. The only base edge absent from both is
`01`, so `Z={01}`. Retain the vertical direction-3 edges at sites
`S={2,3,4,5,6,7}`.

Both facets and the resulting Q4 graph are square-free. The graph has
21 edges, degree energy 118, and total defect -1. Its link L consists
of two K1,2 stars centered at 0 and 1, plus two isolated sites 6 and 7.
Its unique maximum independent set is exactly S, of cardinality six.
It is therefore also the unique minimum-energy maximum completion.
But `C={0,1}` spans the one Z-edge and no L-edge, while S spans no
Z-edge. Equation (1) gives `Q_3=2>0`.

`q4-directional-positive-term.json` contains the exact graph and
independent enumeration/flow certificate. No optimality in all other
directions or in all stars is asserted for this Q4 example.

Even requiring **all directions** to be lexicographically optimal
does not fix this individual inequality: the normalized 126-edge Q6
graph above has directional terms

\[
(-2,-2,-2,2,0,-4),
\]

which sum to `4D=-8` but include `Q_3=2`. It is not claimed optimal
under every single-star replacement. The bounded joint-normal-form
search below found no positive individual term, which is only a finite
observation.

## 3. The Q8/682 reference is rigid under full-direction ties

The immutable input is
`../overlap/q8-683/reference-q8-682.json`. Exact maximum direction counts
are equal to the current counts:

\[
(84,88,86,86,84,84,84,86).
\]

The minimum added weights also equal the current weights in every
direction. All eight completions have 682 edges, energy 7328, and D=0.
The positive-flow certificates are independently replayed from the
original edge set, without invoking an optimizer.

There is a stronger exact conclusion: every one of these eight
lexicographic completions is **unique**. Reconstruct the residual
network of the certified maximum flow. In every direction each site
is either reachable from the source or can reach the sink; no site is
left optional. Any minimum cut must contain the former vertices and
exclude the latter. This follows directly from

\[
\operatorname{capacity}(A,\bar A)-|f|
=\sum_{A\to\bar A}(c-f)+\sum_{\bar A\to A}f\ge0:
\]

equality requires no residual edge from the source side to the sink
side. Thus the cut, and hence the independent set, is unique.
`q8-direction-uniqueness-receipt.json` records the two forced site sets
for each direction. The source file was checked unchanged.

Accordingly there is no single-direction move preserving both true
objectives from this reference graph. This excludes this particular
plateau route; it does not exclude coordinated changes to several
directions or other graphs with 683 edges.

## 4. Bounded multistart diagnostics

The search used random greedy square-free starts, followed by exact
weighted min-cut direction moves. Every accepted move increased the
edge count or, at equal count, reduced degree energy. The smaller runs
also recorded direction-only fixed points; all dimensions recorded
fixed points under both every direction and every single star.

| Dimension | Starts | Terminal stages recorded | Largest edge count | Largest D |
| --- | ---: | --- | ---: | ---: |
| 5 | 24 | Direction-only, then directions and stars | 54 | -2 |
| 6 | 40 | Direction-only, then directions and stars | 129 | -6 |
| 7 | 12 | Directions and stars | 286 | -34 |
| 8 | 12 | Directions and stars | 635 | -102 |

The maxima in the last two columns are separate summary statistics.
There were also eight one-sweep tie probes of the Q8/682 reference;
each made zero changes, in agreement with its exact uniqueness proof.

The Q5/Q6 run contains 128 terminal graphs and 720 independently
replayed directional flow certificates. The larger run contains 32
terminal records, including its eight reference probes. All terminal
graphs and every claimed star condition were directly checked. No
positive D was found. Among the records jointly optimal in stars and
directions, no positive individual Q_i was found either.

These are bounded unsuccessful searches, not exhaustive exclusions.
The seeds, exact final edge sets, certificates, and scopes are retained
in `direction-multistart-search.json` and `direction-large-search.json`.
Large checkpoint receipts are stored as deterministic gzip files;
decompressing recovers the exact original JSON bytes and SHA256.

## 5. A surviving structural obstruction

The regular paired-parity family G_n still satisfies every star and
every full-direction lexicographic condition for all even n>=4. The
independent all-dimension proof is in
`../overlap/facet-cloning-regular-family-direction-optimality.md`.
Its direction links in the first four coordinates split into two
three-leaf stars per core block; in every other direction they contain
an explicit perfect matching. Equal-count direction changes cost
exactly four times the number of removed direction edges in energy.

Thus the stronger normal form still does not imply closeness to an
odd-face graph or a small full signed-operator norm. This family has
nonpositive defect, zero degree variance, and density tending to one
half, so it does not refute a subquadratic-defect target.
