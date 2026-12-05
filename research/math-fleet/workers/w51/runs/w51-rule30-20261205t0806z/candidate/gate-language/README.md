# Finite-state restrictions on a periodic center

For the physical singleton, eventual periodicity of the center forces the effective gate `center(t) || east(t)` to have no eventual period. Two periods would give a common multiple. The next center value and this gate determine the western neighbor, contradicting the expanding western edge.

In every finite labelled directed graph carrying any tail of that gate, one recurring vertex admits two equal-length closed walks with different labels at a common offset. Concatenating them realizes every infinite binary signal at the times `j*L+k` along some legal bounded-state path from that vertex. In particular there are at least `2^m` distinct projected prefixes of length `m*L` for each `m`. This is a conditional restriction on the finite graph language. The physical center conjecture stays open.

Earlier W51 results `W51.MixedClock.Recurrent.distinct_return_loops` and `exponential_words` already established the canonical equal-loop and finite-word counts. The additional conclusion here gives a single infinite legal path sampling any prescribed infinite signal in an arbitrary finite representation.

The original stock Lean 4.33.1 receipts are bundled under verification. The separate sign and cutoff calibration matches the three proof fragments that repair primary diagnostics in canonical job 145704826009. The full repaired canonical modules still require their next hosted check.
