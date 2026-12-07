# Joint refinements of 350- and 376-square inventories

The four 350-square boards and all 195 known 376-square inventories cannot be refined to disjoint oblong labels in the range 1 through 100 using the 190,615 sourced rules. Both sides may undergo arbitrary sequences of replacements. This excludes every 282-square companion for these particular source pairs. The unrestricted geometric packing question remains open.

The verifier checks a lower bound on leaf count and a set of mandatory leaf labels for each parent up to 210. On an internal certificate branch it examines every possible literal stop and every original replacement for the selected parent. A repeated mandatory leaf or a lower bound above 100 closes that branch. The separate count-only bound across each specified 350/282 pair and every 376 ancestor is at least 104.

Run `node replay.mjs /path/to/math-work` in this directory with the pinned Git objects available. All 780 root pairs and all 34,892 relevant recipes are checked. The four 350 inventories are read back from the original coordinate proof. The full 376 masks are compared with the immutable census.
