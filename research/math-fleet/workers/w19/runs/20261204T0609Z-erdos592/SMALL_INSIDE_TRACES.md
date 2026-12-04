# Inside winning traces with at most four left cuts

Take an actual increasing height-three root pair game and a winning
payoff P. Suppose P rejects the failed terminal. If every successful
physical trace accepted by P ends on the inside side and has at most
four left cuts, W19InsideFiveCuts.triangle produces three physical
vertices with all three pair payoffs accepted.

The chronological weave starts on the left. On the inside side the
number of left cuts is exactly one more than the number of right cuts.
The possible left/right cut counts in this theorem are therefore 1/0,
2/1, 3/2, and 4/3. The 1/0 case has unique Architect records [1,0,0]
and [0]. Its proof uses an actual zero right quota and closes an
unopened plain root. The other cases have 3, 27 and 243 distinct pairs
of physical records. Each has a fully checked executable event word.

The records are complete for these cut counts. W19PhysicalRecordTable.actual
extracts positive leaf counts grouped by top child from each actual root
read. W19TableEnumeration.complete enumerates every such table. The
kernel computations in W19SmallTableLookup.two, three and four identify
a matching checked word for every pair of independently enumerated tables.
The certificate generator proposes the words; the Lean interpreter checks
every word, and its soundness theorem supplies the actual three payoffs.

W19InsideFiveCuts.thin gives a stronger necessary condition for a
counterexample. When the original winning payoff has no payoff triangle,
there is one increasing subsequence on which its restriction to records
outside all 274 small pairs is still winning. Every accepted inside
trace in that restricted payoff has at least five left cuts and four right
cuts. This bound leaves the unrestricted three-summand problem open.

The files in verification/ record exact commands, compiler versions,
source hashes, stdout and declaration audits. The hosted request selects
the graph specialization W19FiveCutGraphWitness from drafts/ and rebuilds
its dependency chain on GitHub Actions.
