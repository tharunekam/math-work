# Four levels: first leaves of noninitial runs

## What the graph reads

A vertex has a natural key and places at most one leaf at each numerical time. A leaf's code 0,1,2,3 means that its LCA with its predecessor in that vertex has height 1,2,3,4. The very first leaf may use any of these four codes. Actual ordered height-four trees supply this stream by strictly increasing numerical labels. Distinct vertices need not have disjoint supports for the abstract triangle exclusion: at a tie the pair scan visits the lower-key vertex first. The ordinal extraction uses disjoint supports, for which the scan is the usual sorted union.

For a directed edge, the first key is smaller. Read both streams in natural time; project to the two vertex owners. There are 13 nonempty maximal owner runs, alternating X,Y and starting and ending with X. For each owner discard its *initial* run and retain the first leaf of each remaining run. The six retained X leaves must have adjacent LCA heights 2,3,4,3,2; the five Y leaves must have 1,1,1,1. The implementation defines the directed edge by acceptance by the explicit pair DFA at all sufficiently large times. This is one finite check for finitely supported vertices. The undirected edge is the union of both orientations.

The only nontrivial geometric identity is elementary for nested ordered partitions: the LCA of any two leaves has height the maximum of the gaps between them. For two consecutive retained first leaves, those gaps consist of all gaps in the tail of the earlier same-owner run, followed by the incoming gap of the next same-owner run's first leaf. The opponent's leaves contribute nothing to this maximum. With runs numbered 0 through 12, the nine equations are

| Later run | Earlier same-owner run | Required maximum |
|---:|---:|---:|
| 4 | 2 | 2 |
| 5 | 3 | 1 |
| 6 | 4 | 3 |
| 7 | 5 | 1 |
| 8 | 6 | 4 |
| 9 | 7 | 1 |
| 10 | 8 | 3 |
| 11 | 9 | 1 |
| 12 | 10 | 2 |

The empty tail has maximum zero. There is no constraint on the lengths of runs, the two initial runs' material, the two owners' final tails, or the relative numerical spacings. This is not the run-maximum statistic of the distinct 21-run certificate, nor the last-mark clock model.

## The exact finite invariant

One pair states its number r of owner runs so far and two flags. The flags record whether each owner's currently open interval between retained first leaves has yet reached its required height. Encountering a gap above its required height rejects immediately. A new owner run closes its old pending interval at its first leaf (when applicable), requiring the correct flag, then clears it. All further same-owner points continue the new interval. A first occurrence starts that owner's discarded initial run. Acceptance is state 52, i.e. 13 runs and both final flags clear. The three DFA projections share one sequence of owner/gap symbols; when a symbol is invisible to a given projection, that state is unchanged.

The independent full-value exploration in first_run_lca.py keeps all six actual pending maxima and checks every gap, without imposing a maximum stream length. It finds 18,918 reachable states and 65,334 legal transitions, none accepting for the four-level pattern. An independent direct grouping routine checks a positive three-level calibration. Replacing the six numerical maxima by the above attainment flags gives 5,102 reachable states and 19,454 transitions. No greedy choice of gap or graph-game finish rule enters.

For each fixed AB and AC pair state, pack the allowed BC pair states into one bitset. There are 958 nonempty pairs of coordinates, but only 58 distinct bitsets including the empty one. W19FirstRunData records their untrusted values and proposed images under each one-pair action. W19FirstRunInvariant proves closure under each simultaneous symbol whenever two explicit Boolean checks pass. W19FirstRunCheck computes both checks in the kernel, in small batches. W19FirstRunExclusion proves no finite allowed word, of any length, sends (0,0,0) to (52,52,52). All five audited declarations use only propext and Quot.sound. The receipt records the exact pinned versions and clean outputs.

## From the word to a graph

The graph uses eventual pair acceptance rather than any assumptions on the reader's three chosen cutoffs. On three edges take the maximum of the three thresholds. Their pair words are exactly the owner projections of a single three-owner stream up to that threshold because all three use the same numerical clock. The terminal results 52 on each pair give simultaneous terminal (52,52,52), which the checked invariant excludes. Strict key order orients the triangle transitively. This yields the symmetric irreflexive triangle-free relation in W19FirstRunGraph. It applies to any pullback of the key/stream representation.

To finish the four-summand negative *ordinal* core, the large-set argument must show that every full-type subset contains two vertices realizing the stated thirteen runs, disjoint sorted numeric supports and nine LCA maxima. The invariant itself proves none of those extraction assertions. The ongoing ordinal extraction and the sorted-key-to-word connection are separate tasks; the height-three open classification is a different and still unresolved matter.
