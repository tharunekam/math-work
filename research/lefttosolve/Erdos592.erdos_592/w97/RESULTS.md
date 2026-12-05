# Erdős 592 and the first unresolved exponent

Erdős 592 asks which countable ordinals β have the following property. Every red–blue coloring of pairs from α = ω^β contains either a red subset of order type α or a blue triangle. The first instance in the unresolved three-summand family is α = ω^(ω³). All results here concern supporting statements. The classification and its upstream proof remain open.

## A sufficient condition on word-length rows

Present α as the finite words on a well-ordered alphabet of type κ = ω^(ω²), ordered first by length and then by the tuple order. The length-n row has type κⁿ. Their union has type κ^ω = ω^(ω³).

Assume the blue graph is triangle-free. Suppose that in each row its vertices have only finitely many different sets of blue neighbors in all later rows combined. The finite bound may depend on the row. Then there is a set of order type α all of whose pairs are red.

For each n, the existing square-independent theorem gives a blue-independent copy of row n inside row 2n. This is where the proof eliminates any assumption on edges within the original rows. In each of the resulting rows, select one forward-neighborhood class of full row order type. Finite indivisibility of a power of ω permits this selection. In row j, thin this class again by its adjacencies to a representative in each of the j earlier rows. There are only finitely many binary decisions. All edges between any two resulting pieces now have a single color.

The graph of blue pairs of pieces is triangle-free. An infinite triangle-free graph on the row indices has an infinite independent subsequence. The union of its chosen pieces is independent. For every n this union contains a suborder of type at least κⁿ, so its type is at least κ^ω and at most the type of the host. The matching of identically labeled points in consecutive rows shows that triangle-freeness alone need not give finitely many forward profiles.

The normalized word order, the square-independent theorem, and the finite indivisibility and ordinal embedding tools come from the W19 development, including its adaptation of the accepted Erdős 591 proof by @aliuyar1234. The source modules are W19CubicForwardProfiles, W97ForwardProfiles and W97SuccessorMatching. [Finite-profile verification](https://github.com/tharunekam/math-work/actions/runs/47486799706)

## Allowing finite errors between two rows

A weaker sufficient hypothesis uses a template for the cross-row blue edges. Vertices in each row have finitely many forward profiles in the template. For each vertex in an earlier row, the template disagrees with the true graph on only finitely many vertices of any one later row. In the reverse direction, each later vertex has only finitely many true blue neighbors in any one earlier row among the pairs that the template colors red. These finite sets may depend on the vertex and the other row. Their sizes need no common bound.

After normalizing the rows and making each pair of retained pieces homogeneous for the template, a template-blue triangle of pieces would lift to a blue triangle in the original graph. Pick a point in the first piece, avoid its finite error set in the second, then avoid two finite error sets in the third. The pieces are infinite. Infinite Ramsey on the resulting triangle-free quotient selects a cofinal sequence of template-red pieces. Within their union, each vertex has finite actual blue degree into each other selected piece.

To recover the ordinal rank, a sufficiently large chosen piece contains, in increasing order, an interval of type ω for each point of any prescribed smaller row. Enumerate the cells needed for all the smaller rows by natural numbers. In each cell choose a candidate outside the finitely many forbidden neighbors of points already chosen. Choices within each smaller row preserve its order, so the independent set contains copies of all the smaller row types and has type κ^ω.

The checker compiled the finite-error theorem, the finite-cross-degree corollary and both supporting selection results. The nine audited statements use only propext, Classical.choice and Quot.sound. [Finite-error verification](https://github.com/tharunekam/math-work/actions/runs/47487978560)

The approximation hypothesis has mathematical content even if the graph is triangle-free. Partition each infinite length row into countably many infinite fibers. Between adjacent rows connect exactly the vertices with the same fiber label. This graph is bipartite by length parity. The actual neighborhoods of two different labels in the next row have infinite symmetric difference. They cannot both differ finitely from the same template neighborhood. No finite-profile template works on the original rows, while the even rows alone form a full-type independent set. This example leaves open whether an adequate thinning exists in general.

## Extracting large pieces in physical rows

Write Sᵢ for the intersection of S with the row of length i. If S has type κ^ω, then for every n and every cutoff k, some i ≥ k has Sᵢ of type at least κⁿ. Otherwise the late slices have one common bound. The finitely many earlier rows also fit below one larger power κᵐ. Every finite sum of types below this additively indecomposable ordinal is still below κᵐ, so the whole ordered sum is at most κᵐ. That contradicts the type of S.

For any graph on this host, a full independent set exists if and only if there are internally independent pieces Aₙ in strictly increasing word-length rows, with Aₙ of type at least κⁿ, such that each vertex in one piece has only finitely many neighbors in each other piece. Slicing a full independent set gives the pieces. Conversely, the selection proved in W19CofinalSparseRows turns those pieces into a full independent set. Triangle-freeness is unnecessary for this equivalence. [Cofinal-slice proof](./W19CubicCofinalSlices.lean)

The finite-error profile hypothesis can itself be restricted to any strictly increasing subsequence of word lengths. The resulting full independent set lies in the selected rows. For each n the length-n row embeds into the nth selected row, and these embeddings combine into an order embedding of the whole host. Finite exceptional sets pull back along the row embeddings. [Subsequence proof](./W19CubicSubsequence.lean)

Lean 4.33.1 verified the six named helper modules in 28 successful commands. All 56 output streams were checked against the native receipt and preserved. [Pinned run](https://github.com/tharunekam/math-work/actions/runs/47488873406) · [Native receipt](./receipts/cubic-cofinal-slices-native.json) · [Compiler output](./receipts/cubic-cofinal-slices-streams.json)

## Why the countable subdivision does not determine the ordinal answer

Start with a triangle-free counterexample on ω³ to the full independent-set conclusion, supplied by Specker's theorem. Replace the blue edges on the first ω vertices with an induced copy of any specified countable triangle-free graph, and remove all edges between this prefix and the tail. A blue triangle cannot cross the cut. Every independent subset has an initial part of type at most ω and a tail of type strictly below ω³. The sum is strictly below ω³. In particular the complete countable one-subdivision can occur as an induced subgraph while its independent branch vertices occupy only a small initial segment. The formal construction also works in every negative instance α = ω^β > ω. [Native checker run](https://github.com/tharunekam/math-work/actions/runs/47486013511)

The compatible-chain and finite-fan modules make explicit what the construction does preserve. They retain old branch vertices, old bridges, induced edges and nonedges, and any vertex conditions carried by the stages. Recovery of the intended ordinal type requires further hypotheses on where those vertices lie.

## Why pointwise bounds on neighborhoods do not give uniform bounds

The W19 uniform-rank theorem yields a full independent set when the order types of all neighborhoods have one common bound strictly below the host type. In a hypothetical cubic counterexample, triangle-freeness would still make each individual neighborhood independent and therefore of smaller type. The bound could vary with the vertex.

To see the distinction even on a prescribed collection of source rows, enumerate the vertices of the even rows as x₀, x₁, … . For each t, choose a distinct odd length jₜ greater than both t + 1 and the length of xₜ. In that odd row choose a set of type κ^(t + 1) and join its vertices solely to xₜ. There are no other edges. Each center has a neighborhood of type κ^(t + 1) and each leaf has a singleton neighborhood. For any fixed M only finitely many centers have neighborhood type at most κ^M. Yet the union of the even rows is independent and has full type. A proof that thins by degree must control the neighbors in the retained rows. [W19 uniform-rank theorem](https://github.com/tharunekam/math-work/blob/7303d82acc75f331a6d3dc1cbd799ba312f70c2f/research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/lean/W19UniformRanks.lean)

A row-dependent version of the bound suffices when the selected pieces have enough room for the construction after subtracting each row's bound in the exponent. The derivation gives a necessary large-neighborhood condition for counterexamples. The row-dependent criterion has a written proof. [Row-dependent criterion](./ROW_RANK_GAP.md)

## Remaining obligation

Neither finite profiles on sufficiently large pieces nor a suitable approximation by finite profiles has been established for every triangle-free coloring. An unconditional proof needs a rank-preserving thinning or a different argument that covers the remaining colorings. A negative answer needs an explicit countercoloring and a proof that every independent subset has smaller order type. The full problem also includes mixed three-summand exponents. [Problem statement](https://www.erdosproblems.com/592) · [Prior W19 checkpoint](https://github.com/tharunekam/math-work/blob/7303d82acc75f331a6d3dc1cbd799ba312f70c2f/research/math-fleet/workers/w19/runs/20261204T0609Z-erdos592/CONTINUATION.md)
