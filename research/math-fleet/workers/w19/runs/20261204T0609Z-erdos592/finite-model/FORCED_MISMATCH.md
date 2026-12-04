# A finite obstruction to synchronized cuts

Take three initial winning pair games AB, AC and BC on the same strictly
increasing sequence. Each terminal payoff implies an edge of one
triangle-free graph on the common finite-height vertex type. The three
payoffs and their starting clocks may differ.

The two games incident to a physical vertex share its headers. At each
new node we allocate as many child positions to both readers as their two
quotas allow, and give any remaining positions to the reader with the
larger quota. The original unmarked children are filled as well. After
the first three common cuts the AB, AC and BC games are all live at
their left endpoints. Each of the three physical owners retains its
typed cursor and the two decorations of every saved frame.

W19ForcedMismatch.rootMismatch proves that a finite sequence of
common cuts, in cyclic order A, B, C, reaches an active owner whose
next pending marked-child depths disagree between the two games.
Every step has one fresh numerical clock and actual original-script
prefixes on both incident sides. Every reached state keeps all three
winning payoffs on the original sequence. The differentReads theorem
identifies the disagreement directly in every two increasing residual play
histories. Count the Architect digits before the next cut, ignoring
Builder moves, with exhaustion counted as a separate outcome.

Two facts make this a finite obstruction. Equal pending depths on a
balanced stack let both games take the next physical cut. If both
views have exhausted their marks, the remaining scripts coincide and
are plain. Finishing the three actual games then realizes all three
graph edges. Otherwise each synchronized handoff strictly lowers the
ordinal rank of the moved scripts. After three successful handoffs the
first owner's new script has strictly smaller rank, which proves
termination by well-founded induction even when quotas are unbounded.

The disagreement may compare two finite depths or a finite depth with
exhaustion. The theorem supplies a reachable obstruction to continuing
with exclusively common cuts. Completing the triangle in the remaining
asymmetric cases requires handling a cut in just one incident game.
