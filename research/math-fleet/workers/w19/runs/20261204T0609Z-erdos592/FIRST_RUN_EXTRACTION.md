# Proposed two-vertex extraction for the finite four-level word space

**Status:** mathematical construction under investigation; neither an ordinal negative result nor a checked graph-coloring proof. This uses a different notion of run profile from Schipperus's level of an actual run endpoint and from the worker's run-maximum automaton. A separate sound bridge to the precise retained-first semantics is essential. The proposed reversal below relates it to the retained-last synchronous obstruction, not automatically to a run-maximum automaton.

## Carrier and the proposed relation

Let W₀ = ℕ and Wⱼ₊₁ consist of all finite words over Wⱼ, ordered by length and then lexicographically. If a W₄ vertex has outer length n and flattened raw natural leaves x₁,…,xₘ in its intrinsic tree order, define its numeric labels recursively by s₀=n, sᵣ=sᵣ₋₁+1+xᵣ. They increase strictly. Empty subtrees emit no leaf labels; the finite marked extraction must guarantee the required marked leaves exist. For a pair with distinct numeric leaf lists (no ties across owners), merge their numeric labels and divide into maximal constant-owner runs. For each owner discard its *own* initial run marker, then retain **the first leaf of every noninitial run of that owner**, including its terminal run. The initial A and B runs themselves still participate in the containment/orientation test. For each owner take the LCA heights of consecutive retained first leaves in its tree. This yields that pair's two height profiles. A candidate blue edge would specify such profiles and a specified initial/final owner order. For the specific inside profiles below, reversal gives a proposed mathematical bridge to an existing last-nonfinal-marker obstruction; no unproved semantic correspondence is treated as a Lean receipt.

## How the top length handles two forced prefixes

Take an arbitrary subset S of full W₄ order type α₃^ω, where α₃=type(W₃). Initially choose an outer-length slice n_A of S carrying enough marked branching positions for the first owner's prescribed finite top-level layout. Use one marked top child to obtain a nonempty leaf-bearing subtree. Advance through that child and the intervening fixed top-child/inner prefixes until about to choose a free natural leaf in a *later* marked top child. All emitted A labels, including the arbitrary prefix before the first marked child, form one nonempty finite initial A segment. Its maximum M_A is now known.

Choose a second outer length n_B>max(n_A,M_A) whose S-slice has the required finite branching. Why this stronger selection is possible: the finitely many slices of lengths at most N have total type bounded by a finite power of α₃ and hence strictly below α₃^ω. The tail of a full S therefore still has full type by ordinal indecomposability (here the prefix is an ordered initial segment), and the below-alphabet extraction can be applied to that tail. All B labels start above n_B, so the entire initial B segment is above the already committed initial A segment. The shortlex order compares n_A<n_B and therefore orders A<B.

Advance B the same way. There are two nonempty finite initial segments, A₀ and B₀, with all B₀ labels above A₀'s maximum. Their initial markers are deliberately discarded for both owners. Each next controlled natural leaf may therefore lie in a later marked top child without forcing a height-four first *retained* gap. This detail is essential: retaining the very first run of each owner would force uncontrolled or top-padded gaps and would not match the available obstruction.

The required global trace is A₀,B₀,A₁,B₁,A₂,B₂,A₃,B₃,A₄,B₄,A₅,B₅,A₆. The target first-owner cuts are the first leaves of A₁ through A₆, with five consecutive LCA heights (2,3,4,3,2); the second-owner cuts are the first leaves of B₁ through B₅, with four heights (1,1,1,1). No artificial endpoint padding is part of either word.

## Interior and termination protocol

On each prescribed owner turn, resume at a designated free natural leaf. At the natural level the choices form an infinite subset of ℕ, so choose a raw value sufficiently large that the new cumulative label exceeds the last numeric label emitted by either owner. It is the first leaf of the new run. Continue the current tree construction, emitting all intermediate fixed/skipped children and leaves, and stop immediately before the next designated free natural choice of this owner. Its emitted segment is finite. Its maximum can be exceeded by the other owner's next free natural choice. Inductively there are no ties or accidental extra owner changes, and the first leaves of interior runs coincide with the designated points.

To assign desired interior LCA heights, prescribe a finite marked subtree at each owner. Choose different marked children for a required split and the same marked ancestor for smaller-height splits. Use enough bounded-freedom levels at each ancestor to carry the finite quotas; read fixed prefix/suffix subtrees from the actual chosen family. Lower-level extraction is applied to the rich set of *whole* next-child choices whose completion still preserves required freedom in the upper suffix. Only after the marked child itself finishes may the construction commit its entire value, so its membership must preserve that residual. Formalizing this nested continuation invariant is unfinished. If it works, arbitrary extra leaves between retained points do not change their LCA in the original tree; they need not contain a numeric gap at the relevant structural boundary.

For an inside pair ending A,B,A, for example, the penultimate turn of B starts at a fresh designated leaf after the preceding A maximum; choose an arbitrary legal completion of B and emit it in full. Then resume A at its reserved free natural choice above B's final maximum and complete A. This avoids extra suffix runs. The same protocol with owners exchanged handles an endpoint ending B,A,B. For the designated profiles the final retained LCA heights are two for A and one for B; do not reserve an extra top split after these markers. Arbitrary remaining suffix leaves are emitted inside their owners’ final turns, so they introduce no new retained marker. Each owner's final turn must start at a still-available fresh leaf except in a degenerate case explicitly treated separately.

## Reversal and the finite obstruction

For two owners with the first strictly containing the second in numeric extent, reverse chronological order and simultaneously mirror each owner's finite tree (reverse sibling order throughout). Containment and the outer owner are preserved. Each first leaf of a noninitial owner run becomes the last leaf of a nonfinal run of that owner. The order of retained markers of each owner reverses; LCA height is unchanged by mirroring, so the height words reverse. The prescribed X=(2,3,4,3,2) and Y=(1,1,1,1) are both palindromes. In a putative triangle the reversal must be performed **globally**, once on the common merged trace, and once for the common physical tree of each vertex. It is not three independent pair-specific reversals. This is the route from an actual triangle to the known finite last-nonfinal obstruction. Its synchronized projection/turn bridge and exact finite certificate still need explicit checking. The reviewed run-maximum encoding measures a different statistic and cannot replace it.

## Remaining proof obligations

1. Verify native Lean extraction for bounded alphabets, the bottom natural alphabet and actual shortlex slices. The word carrier uses the accepted 591 rank proof with attribution; the branching estimates are new.
2. Construct the marked subtree / nested-continuation witness with timing and actual membership in S. Make explicit at each switch which natural leaf is free before the other owner's next numeric bound is known, including empties and prefixes.
3. Prove the padding/tail selection and actual labels satisfy the exact retained-first semantics, including first and last owner runs, disjointness and chosen orientation.
4. Prove the synchronized reversal/projection bridge for the stated palindromic profiles, using first-noninitial versus last-nonfinal markers for **each** owner and the same physical trees across pairs. Then connect it to a checked finite impossibility for exactly those profiles.
5. The resulting goal would concern γ=4, the first negative-region ordinal ω^(ω^4). It would not on its own cover arbitrary countable γ with at least four indecomposable summands, other known regions, or the three-summand question.

## Verified four-level physical extraction

The actual implementation uses the first leaf of every noninitial owner run.
The initial A and B runs have an explicit marked dummy. After discarding
those two dummies, the thirteen alternating runs retain six A marks and
five B marks. No reversal or eager final handoff enters the raw automaton.
At the one-word level, `W19FixedLengthPrograms.fixed_A/fixed_B` obtain a
real member of the original full family on every complete causal run, with
outer length fixed before any fresh-label demand. The selected trees have
physical mark-gap maxima [4,4,2,3,4,3,2] and [4,4,1,1,1,1], including the
incoming height for their dummy. These are the checked conclusions
`W19PhysicalHeights.scanned_A/scanned_B`, derived using recursive
`W19GeometryLaws.wordGeometry`; intermediate filler leaves and empty
children are included. Dropping the initial dummy and the initial retained
point's unconstrained incoming gap gives the desired internal gap words
[2,3,4,3,2] and [1,1,1,1]. The direct raw first-run DFA exclusion is a
separate verified theorem (see FIRST_NONINITIAL_LCA in the frontier notes);
the generic combination with actual numerically merged streams is tracked
separately. These component receipts do not assert the full 592 classification.
