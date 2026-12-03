# MO138313: known exact urn probability

This run contains a fresh execution of the unchanged original checker against the actual server-created candidate `7f6741f452cc34e350178b613a4a5fa8179dbafd` on main `099ae122fa4a4055418e03952e297907267d30a4`. The run passed in 100.068 seconds with the exact original statement guard and only the permitted final theorem axioms.

For every natural R,B and positive n, the theorem computes the probability that red reaches n draws before black in sampling without replacement. With N=R+B and w=min(N,2*n-1), the numerator is the sum from j=n to min(w,R) of choose(w,j)*choose(N-w,R-j), and the denominator is choose(N,R). The sample space consists of all R-element subsets of the draw positions. The cutoff and hypergeometric-tail argument were given by nsrt and Henry in the original 2013 MathOverflow discussion; this is a formalization of that known exact answer. It does not claim a new formula, approximation or optimal numerical algorithm.

The `current-head` packet preserves the proof and compiled source bytes, actual invocation records, full logs, verdict and independent binding. Its manifest explicitly records any public metadata redactions. The older local accepted packet remains unchanged and is not duplicated here. This fresh execution adds no distinct mathematical result or independent discovery to the accepted batch.

The exact previous worker STATE is preserved in `prior-state.json`; unrelated historical records, exclusions and backlog remain in the new STATE. The prior A203278 PR132 and A202941 PR133 hosted-success observations are retained. A separate observation records the actual MO107955 submission. No MO107955 hosted-success observation is included. No merge or leaderboard credit is inferred.

MO138313 is locally checked and awaiting its coordinated submission. This research evidence checkpoint does not assert a MO138313 proof PR, hosted acceptance, merge or credit.
