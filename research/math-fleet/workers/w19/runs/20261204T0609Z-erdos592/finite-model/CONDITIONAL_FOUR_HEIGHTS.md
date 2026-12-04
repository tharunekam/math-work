# Four-height contradiction for positive fixed records

Let X and Y be ternary gap words with |X|=|Y|+1, and let u and w be
the first and last heights of X. W19FourHeights.conditionalFourHeight
proves an exact triangle in every winning inside game with these two
fixed Architect records when Y is nonempty, max(Y)<u and max(Y)≤w.
The stronger W19FourHeights.endpointTriangle needs only u>1 and all
Y heights at most w. A terrain height below u suffices even if none
of the actual Y heights lies below u. Both theorems allow arbitrary
word lengths and take the original root-winning strategy as a hypothesis.

## At the first global maximum

Choose the first index q with X[q]=M=max(X). If q=0, the checked
first-host theorem already gives the triangle. For positive q, the
three S(q) fit tests compare X[:q] with u, X[1:] with M, and Y[:q]
with w. The second comparison always holds. Every X height strictly
before q is below M. Consequently S(q) failure implies either an r
in X[1:q] with u<r<M, or a y in Y[:q] with w<y.
W19FourHeights.avoidedFirstMaximum transfers this disjunction to
every triangle-avoiding fixed-record win using the physical S(q)
constructor. The bound on Y excludes the second possibility. Choosing
a terrain height a<u would make a<u<r<M in the first possibility.
Ternary heights take values from 1 through 3, so a chain of four
strictly increasing heights is impossible.

## At the last global maximum

For the static U(p) test at the last occurrence p of M, all X heights
after p are strictly below M, while X[:-1] is bounded by M.
W19FourHeights.lastMaximumFailure proves that a failed U(p) test
forces either w<r<M for some r in X[p+1:], or u<y for some y in Y[p:].
W19FourHeights.lastMaximumBounds proves the U(p) tests hold whenever
there is a terrain height below w and all heights in Y[p:] are at most u.
Transfer of this mirrored conclusion to the original game awaits a
kernel-checked general U(p) physical constructor. The unrestricted
height-three game and remaining mixed-profile cases are still open.
