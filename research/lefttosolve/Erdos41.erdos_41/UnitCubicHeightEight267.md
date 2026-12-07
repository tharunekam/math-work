# An eight-term root of maximal unit-cubic depth 20

For the prescribed increasing row $[0,3,8,26,43,107,161,267]$, the largest length of a $B_3$ extension satisfying the inclusive deadlines $a_i\le i^3$ is exactly 20.

The checked depth-20 witness attaining the earlier price $1111/1125$ is
$$[0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722].$$
Its 1,540 unordered triple sums are distinct.

The native depth-21 decision splits the first new rank at all 144 legal ninth entries. The corresponding exact searches visited 312,867,226 nodes in total and returned no length-21 extension. The strict testing price $9262/9261$ implements precisely the inclusive unit deadlines through rank 21, since $0<i^3/9261\le1$ for $1\le i\le21$. The complete per-child record is rank21-6339-unit-root8-by-child.json, present at 8587094fc136441e19f86090afdcc7c1f7441572. Any longer row would furnish such a length-21 prefix.

The larger seven-term base $[0,3,8,26,43,107,161]$ has 140 admissible eighth entries. The 267 child has the exact height above. The remaining eighth children have independent unit-cap work records. For a selected child, `node unit21_seven_site_frontiers.cjs EIGHTH NINTH` replays its rank-21 subtree; omit NINTH to replay every ninth entry for that eighth child. Its recurrence uses the ordinary moving-origin signed ledger. The global existence of a unit-cubic length-21 row remains open within this project.
