# The pivot cannot lie in the fifteen-point signed hyperplane

Let a regular ternary ambient construction with a weight-twelve pivot z have nonpivot multiplicity histogram (11,0,23,4) at weights 1,2,3,4. The fifteen nonpivot marks with weight prime to three span a six-dimensional vector hyperplane H. Then **z must lie outside H**.

The 4,458 possible maximum-pair boards, checked before choosing z, were enumerated in FIFTEEN-DOUBLE-HOSTS.md. With z in H, only 32 support and pivot choices pass the necessary incidence and geometric constraints in PIVOT-SECTION-RECOVERY.md. Their 176 possible internal-plane and maximum-omission assignments each put precisely two pivot planes in H.

There are 121 projective directions in H/z. The 37 pivot planes are disjoint away from z. The two planes contained in H project to four directions each; the other 35 meet H in a line through z and project to one direction each. Consequently exactly 43 directions belong to pivot planes, leaving 78 other directions. Each of the latter fibres consists of three ordinary physical points. Indeed every marked short, including a multiplicity-zero short, belongs to a pivot plane. Each ordinary point has exactly one host.

Each of the 176 states determines the whole H support K of positive nonpivot marks, its four maxima, the internal nonpivot planes, and the one omitted neighbor of each maximum. Charge the nine ordinary points on each internal plane to that plane. Each pair of H marks joined by an exterior maximum host determines its whole line in H, so charge both ordinary points of that line. Subtract these assigned hosts from the required nonpivot valency of each mark. A direction supporting a mark is reserved for its pivot host, and a direction containing any charged ordinary point must be among the 78 nonpivot directions. There remain between zero and four of the 78 directions to choose.

For every choice, generate all projective lines of H. An additional owner must be the intersection of H with an exterior nonpivot plane and therefore a whole line. Such a line avoids z and the already charged ordinary points. Any unmarked point on it belongs to one of the 78 nonpivot directions. It can contain at most two marks by the cap property; if these marks are an already assigned pair or an omitted maximum pair, the line is impossible. Select lines so that every outstanding ordinary point occurs exactly once and each positive mark receives its outstanding valency. This is a necessary condition for the original hosts.

The 176 states give 174,588 complete fibre choices. Exactly 66,820 survive individual point and mark domain counts. **None has a line cover.** The coordinate-based C++17 implementation constructs all 11,011 projective lines, does not require the two remaining pivot planes to be simultaneously realizable, and discharges the line-cover test in 3,726,428 search nodes. An independently written Python enumeration tests those pivot planes as well, then performs a bit-set cover search. The counts agree case by case.

From the square-282 directory run the following on the 176-state file from the preceding checkpoint.

```sh
OPENBLAS_NUM_THREADS=1 python inside-axis-cover.py > inside-ordinary-covers.log
c++ -std=c++17 -O3 verify-inside-lines.cpp -o verify-inside-lines
./verify-inside-lines inside-states.tsv > independent-inside-lines.log
python compare-inside-covers.py
```

## Exterior work that remains

In the only possible pivot location, H contains all six two-maximum quadrangles and five weight-three marks. Eighteen exterior positive marks must simultaneously fulfill matching constraints. The 4,458 input boards consist of 1,661 verified projective orbits, with sizes one, two, four or eight. The action preserves all fifteen signed marks, the four named maxima as a set, and all six prescribed marked host sections. Two marks determine a host line; three or four determine an entire marked plane. The first 1,650 fully evaluated original boards cover 1,179 orbits, representing 2,244 boards. The 482 unexamined orbits are subdivided among three disjoint lanes in rank-six-exterior-queue.json. All 12 additional exterior H section orbits listed in next-physical-sections.tsv have been excluded by complete affine matching searches. The first three separately checked orbits were reported earlier.

The original per-board generator retained old candidate lists when it changed a partially marked plane. This could repeat labelled sections and unnecessarily increase running time. Every correct choice remained available. The revised generator clears that scratch list at each new physical plane assignment. On a 16-board control the old and new outputs have the identical five distinct physical sections. Counts of labelled outputs before this change include repeated labels and are not projective orbit counts.

The immutable frontier-002 archive preserves the three stopped original ranges and the complete per-root records from the 12 affine tests. Restore it with restore-282-frontier.py. For new source-board work use only the three canonical lanes, one invocation of python run-exterior-queue.py LANE NEW_OR_EXISTING_STATE_DIRECTORY per lane. The final integer of each completed board record is the byte boundary of its retained sections. Re-running an interrupted lane truncates incomplete output to this boundary and picks up from the first uncovered board. Source inputs and enumerator hashes are checked in a persistent manifest. The underlying statement MO-460505 remains open.
