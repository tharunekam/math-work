# Exact deadlines for four occupied sites at arbitrary positions

For each nonzero forcing word with period 1 through 9, the western half first hits its R2 black-time witness by age 239 whenever the initial row has at most four black cells. The individual period maxima are 9, 33, 37, 76, 102, 127, 156, 195, 239. Each bound is attained. For period nine, the word with its sole black bit at phase five and the four sites 4, 63, 84 and 148 first witness at 239.

An arbitrary initial site beyond the current first witness cannot change that witness. For every audited seed, take its first witness, retain each possible next occupied position up to that time, and recur up to depth four. This covers unbounded site positions exactly, including every empty or shorter row. W51’s existing standard-kernel theorem W51.ForcedSparseSeed.sound formalizes this reduction. Its earlier three-site instantiation ends at age 187; the four-site calculation below is a new finite parameter.

The integer implementation takes 16,369,603 Rule 30 ticks on 424,203 distinct recursion nodes, with the word counted as part of the node. An independent breadth-first implementation evolves up to 32 initial rows through the physical local rule at once. It independently reconstructed all 424,203 nodes and all per-word first-hit maxima using 165,169,329 packed cell updates. Every one of the original three-site node totals and nine maxima matched its historical signed census.

The all-word four-site statement has been checked by these two executable searches. Its new Lean ground certificates remain a separate verification obligation. The original R2 claims allow arbitrarily many occupied cells.
