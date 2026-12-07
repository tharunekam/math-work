# Balanced 21-point halves on 90 sites

A 90-site selection with 21 sites in each half is described by a pair of
45-bit words. Read the left word from position 0 towards the middle. Read the
right word from position 89 towards the middle. The input is the eight
delta-coded population-21 chunks already stored under census/population21.

Three occupied sites in one half at x, x+d and x+2d forbid x+3d in the other
half. The fourth site lies in the 22 positions nearest the midpoint. The
one-sided sieve tests whether the other word can avoid those forced omissions.
Of 8,281,508 enumerated 21-point words, 1,224,447 have at least one possible
mate in this direction. There are 398,030,802 ordered forward matches before
filtering both words and 85,029,263 after it. Applying the same test in the
reverse direction leaves 8,768 ordered matches. Reflection exchanges the
words, giving 4,433 pairs up to reflection, including 98 with equal halves.

Each row in balanced-crossings.tsv gives the two words, the start, and the
positive common difference of a progression with two selected sites on each
side. The independent checker validates each witness on the physical board
and checks exact set equality with the surviving pairs. It computes forced
omissions from starting positions and enumerates pairs with a split 11+11 bit
index. The producer instead computes from ending positions and uses a prefix
tree.

Run `python3 checked/replay.py /path/to/census/population21 balanced-crossings.tsv independent.json`.
The original independent run exited 0 and verified all 4,433 records. This is
a native exhaustive result for this population census. A Lean proof of the
registered interval bound still requires a kernel-checked coverage argument.
