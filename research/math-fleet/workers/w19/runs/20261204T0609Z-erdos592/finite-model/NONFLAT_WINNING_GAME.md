# A genuine inside win with no flat or root-quota-bounded right profile

## Conclusion and exact scope

A winning strategy in the three-level positive-child game cannot in general be thinned to a flat right profile, even on an ordinary symmetric graph payoff. There is an explicit example in which every winning inside play has exactly two marked right superblocks, no uniform bound on its smaller-height gaps, and a hard first-side signature. The unbounded parameter is selected by Builder **after** the right root quota is visible. This rules out deriving flatness or a bounded-defect promise from bare existence of an inside win plus subsequence thinning.

It is **not** a counterexample to the ordinal partition relation. The graph below admits an order-preserving copy of the entire ordinal as an independent set. One can explicitly make it contain a triangle without altering any legal game payoff. The example does not settle what a triangle-free graph with no such independent copy can force.

## The actual script and the online quota policy

Use the accepted 591 `Script.node/leaf/finish/untilCut/interleave/increasing` conventions, iterated one more positive node. Each marked superblock chooses n+1 marked blocks; each marked block chooses n+1 marked leaves. Unmarked children choose none. All physical children are actually built; the selected indices and the subsequent physical arity are globally increasing Builder numbers. The formal recursion is `W19CursorTransfer.sub` with `W19ControlShape.root 2`. The 591 source is pinned at [618a8ba165fb9d0097808c5bf546444d1790f289](https://github.com/lefttosolve2/open-math-agents/blob/618a8ba165fb9d0097808c5bf546444d1790f289/proofs/Erdos591.erdos_591.lean).

Let k denote the actual natural-number **value** supplied for the first marked leaf of the right tree. Prescribe the following nested numbers of marked leaves, with inner lists the successive marked blocks of one marked superblock:

    X = [[4,2], [1,k+2]]
    Y = [[2],   [k+6]]

A root quota is raw (both are 2); other positive quotas above are represented as Architect choice one less than the quota. Use the current vertex, its current marked-child ordinal, and the known prefix of the game history to supply those choices. In particular the policy never sets an initial quota based on an unseen k:

- X's first marked superblock has two marked blocks, of 4 and 2 leaves. Its first six cuts are therefore independent of k.
- At X's first cut, Y starts, enters its first marked superblock and its sole marked block of quota 2. Its first marked numeric leaf supplies k and then immediately cuts.
- Y only requests its growing k+6 leaf quota in its second marked superblock, after two Y cuts. Its one-block superblock quota was already fixed independently of k.
- X only requests its growing k+2 leaf quota in the last block of its second marked superblock, after the first superblock's six cuts and the following singleton cut. All of those come after the first Y cut. The policy can remember k and use it in both later contexts.

Thus every Architect decision is a function of the **actual past**. The first marked child always exists: the index requests are distinct positive integers strictly below the physical arity. A positive subtree is mandatory and an unselected subtree is cut-free (`W19MarkedCuts.subTrueMandatory`, `subFalseNoCuts`); enlarging an arity inserts only genuinely built physical filler outside the marks.

## Winning an actual inside payoff

Take as initial restricted payoff “a successful inside pair with the two specified marked skeletons and k as above”. Every globally increasing legal Builder play following this policy has exactly k+9 left and k+8 right cuts. The scripts alternate at each cut. Before k appears neither side can prematurely end: X has six fixed initial cuts and Y has two. From that point the two total counts are determined. The first k+8 left cuts can all be answered by right cuts. After the last, extra left cut, the right script finishes its remaining unmarked physical suffix; the left then finishes its own. No cut ever occurs inside the final `Script.finish`, so the terminal flag is true. Every finished branch has the specified payoff, not just a selected sample branch.

This is an actual winning `.outcome f true` for **every strictly increasing f**. One can see this directly by well-founded induction on the residual labelled game with the above strategy memory and its extendible legal prefix: at an Architect node take the indicated quota; at a Builder node all sufficiently late f(i) exceed the current clock, so apply the induction hypothesis to those children; the terminal case is the preceding cut-count and finish analysis. The shared f need not have any density property. The number of Builder actions can be enormous but is finite on each play, since the depth is fixed and every disclosed quota/arity is a particular natural number.

The first-side gap word is

    1,1,1,2,1,3,2 followed by k+1 copies of 1.

It has a single 3 at zero-based gap index 5, initial and final height 1, and height 2 on both sides of that 3. The right word is

    1,3 followed by k+5 copies of 1.

Its first and last heights are 1; neither gap neighboring the first-side height-3 boundary (right positions 4 and 5) has height 3. It is nonflat at every k. At its actual root branching node D=2, the number of sub-3 defects is k+6. Choosing a smaller level does not produce one containing node: the right cuts lie in two different marked superblocks.

Fix any proposed bound B(2), or even a finite-valued-in-Nat bound evaluated from the particular prefix just before Builder supplies that first marked right leaf. At that leaf one may take f(i) strictly larger than the bound on every sufficiently late i. All winning completions of the restricted payoff then have k+6 defects, exceeding it. A strictly increasing subsequence is still unbounded. Thus no further thinning or alternative winning strategy for **this payoff** can enforce the proposed bound as a winning payoff. For the prefix-dependent version, obtain a live prefix at the first right marked leaf by choosing winning successor witnesses; some such position occurs on every successful completion. Its marked status and the prefix bound are fixed before the next Builder choice. This is stronger than merely exhibiting one policy with unnecessarily many cuts.

## A symmetric graph which recognizes the same forms

The marked profiles here can also be detected from the two physical vertices on every legal play. A physical tree's **transcript** records its root arity and all descendant arities and leaf values in preorder. It omits the auxiliary marked-index Builder requests and all Architect actions. Tag every token with its vertex owner and its node/leaf address.

For two trees whose separate transcripts are strictly increasing and numerically disjoint, merge all their tagged tokens by increasing value. Decompose this word into maximal consecutive runs of one owner. Name the owner of the first token X and the other Y. Require the last run also to be X. For each owner omit its final run; mark the address of the last token of every remaining run, rejecting unless these tokens are leaves. Discard all unoccupied blocks and superblocks from each recovered marked skeleton. Finally require the recovered X,Y skeletons above with k equal to the value of the first recovered marked Y leaf. Join exactly those unordered pairs by an edge. This is a symmetric, loopless predicate on the ordinary Word³ vertices: disjointness prevents a loop, and orientation is recovered from the unordered pair.

**Recovery on a legal inside play with positive cuts.** The merged physical order is exactly the chronological order of its physical tokens, since the actual Builder clock covers every number used by either game. A cut is issued immediately after the value of a marked leaf. Before another cut, the new owner must issue at least that later marked leaf's numerical value. In particular no genuine cut-to-cut turn is invisible after removing administrative indices. Each final cut's owner's remaining block contains an actual unmarked physical leaf: the last marked index is strictly below the total arity, and physical children run through that total. Hence each trailing no-cut finish segment contains at least one physical token too. The left/right runs are therefore exactly the genuine alternating turns and final no-cut segments. Omitting an owner's last run removes precisely its final no-cut segment; all earlier run endpoints are its actual marked leaves. The root's first arity is before the first left cut, so the orientation recovered from the first token is the original orientation. Thus the policy wins the symmetric graph-valued inside payoff, and any successful inside play with such an edge must satisfy the same recovered quotas. A zero-cut endpoint cannot counterfeit the required run counts.

The role of the auxiliary mark indices is deliberately limited: the graph does not attempt to read their values from the tree. It reads only the marked leaf endpoints of owner runs; the skeleton records their actual common marked blocks/superblocks. The control-word comparison and the run argument concern different representations.

**Full independent copy.** Map every root word w to the word with one empty superblock prepended. This increases all root lengths by one; when the lengths agree, the identical new first child leaves the lexicographic comparison of the old suffix unchanged. Hence this is an order embedding for the canonical length-then-lex word order. Every image transcript begins with a positive root arity and then the empty superblock's arity 0. It is not an increasing transcript and has no incident edge for this graph. The image has the whole source order type. If an example with an explicitly known triangle is desired, add the three edges among any three non-increasing vertices outside this image; no legal increasing play ever returns one of them. For example take three words with nonempty first superblock of arity 1, root lengths 1,2,3, and non-increasing initial two entries. Their first superblock is not empty, so the displayed independent copy remains untouched.

Consequently the game obstruction is real even for a graph payoff, but neither a triangle-free countergraph nor a graph without a full independent copy has been produced here. To exclude this behavior for a putative ordinal counterexample, a proof must use additional graph structure or the already-forbidden full independent copy; it cannot rely only on the finite-history thinning theorem.
