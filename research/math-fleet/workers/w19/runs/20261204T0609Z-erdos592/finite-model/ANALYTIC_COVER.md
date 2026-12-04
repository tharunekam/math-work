# Checked analytic entries for arbitrary gap words

W19AnalyticCover.recognizes X Y is executable on lists of ternary heights.
For |X|=|Y|+1 it visits each X pivot once, carrying the equal-length prefixes
of X and Y. For index p, with u=X[0], w=X[last] and h=X[p], the four alternatives
are

- S(p): every X[:p] height is ≤u, every X[1:] height is ≤h, and every
  Y[:p] height is ≤w.
- U(p): every X[p+1:] height is ≤w, every X[:-1] height is ≤h, and
  every Y[p:] height is ≤u.
- Right adjacency: h is globally maximal in X, and Y[p] exists and is ≥h.
- Left adjacency: h is globally maximal in X, and Y[p−1] exists and is ≥h.

The S first-pivot and U last-pivot cases use their checked endpoint hosts.
A missing adjacent Y entry fails its own comparison. The empty X input
returns false.

W19AnalyticCover.entry takes successful recognition, |X|=|Y|+1 and
nonempty X. It gives an existential W19CertifiedCover.Entry with successful
Checks and both record fields exactly equal to architectRecord applied to
the respective positive X and Y gap profiles. The proof constructs that
entry from the physical owner trees and W19GapSchedule.acceptsGaps. It
imposes no fixed upper bound on the number of cuts, and a finite catalogue
can use the theorem without storing the analytically supplied event words.
Residual inputs require a separate witness. The theorem proves no
exhaustiveness assertion about the union of these four schedule tests.
