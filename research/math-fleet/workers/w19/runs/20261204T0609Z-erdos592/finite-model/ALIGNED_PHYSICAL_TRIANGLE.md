# Actual height-three triangles for arbitrary aligned profiles

Worker w19, Erdős 592. Let Y be any finite sequence of gap heights in {1,2,3}, including the empty sequence, and let j be any one of these three heights. Set X = Y ++ [j]. The left root has one more selected leaf than the right root. W19AlignedPhysicalTriangle.acceptsAligned proves, for all such Y and j, that a finite word indexed by the prescribed physical masks is accepted by W19ExactWord on the Architect records decoded from X and Y. W19AlignedPhysicalTriangle.triangleAligned turns a winning fixed-record original game on these records into three common physical vertices satisfying the three original pair payoffs.

W19AlignedPhysicalTriangle.triangleUnit specializes this to unit gaps of any length. For every natural n, the right tree has n+1 leaves and record [1,0,n]. The left tree has n+2 leaves and record [1,0,n+1]. This includes the singleton right tree and has no upper bound on either terminal quota.

## Physical construction

Start with a tree consisting of one leaf marked for both incident games. For each gap in Y, append a both-marked leaf. A gap of one extends the final block, two starts a new block inside the last top child, and three starts a new top child. C retains this entire tree. A appends another both-marked leaf at gap j. B appends a leaf at the same gap marked only for its second game. Thus B's first projection has Y and B's second has X. The two A projections have X and both C projections have Y. W19AlignedPhysicalTrees.realize proves all six identities on the physical boundary streams.

There are m = length(Y)+1 full rounds of A, B, C. Each move marks both incident games. If the three clocks begin a round at the same even k, A sees even AB and AC. B then sees odd AB and even BC. C sees odd AC and odd BC. The three clocks all end at k+2. After the last round, C has exhausted all of its physical leaves, blocks and top children. A makes its final both-marked move, then B makes its second-only move. AC and BC are now odd, the original closure condition. W19PhysicalRounds.round and finish prove both incident turns prior to every physical move. The legality argument applies to any three tree shapes with these leaf masks.

The result supplies schedule existence for the whole aligned inside family and an actual fixed-record triangle. Profiles whose left prefix differs from the right and Game payoffs that allow adaptive choices among unbounded records remain outside its statement. The official Erdős 592 classification remains open.

## Reuse

Use acceptsAligned to obtain the original accepted event word with its exact chronological owner/mask projection. Use triangleAligned when the family records have already been identified with the two decoded profiles. Use triangleUnit for the displayed explicit Architect lists. ALIGNED_PHYSICAL_TRIANGLE_VERIFIED.json lists all three native sources, audits, runner scripts, receipts and their dependency on the checked gap-schedule source packet.
