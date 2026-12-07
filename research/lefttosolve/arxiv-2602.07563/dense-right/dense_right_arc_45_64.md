# A physical natural-circle arc through 45/64

For all sufficiently large ranks, the balanced physical transform does not vanish on either closed arc
\[
 u(t)=\frac{2t\pm i(1-t^2)}{1+t^2},\qquad 1/2\le t\le45/64.
\]
These arcs extend the previously closed balanced truncation through \(\Re u=4/5\). The new endpoints are \((5760\pm2071i)/6121\). This is a boundary statement.

In the unit parameter \(s=4(t-1/2)\), the closed input interval ends at \(13/16\). Its exact integer dyadic tiling consists of 111 closed leaves. With \(v=2u\), the derivative bound \(|dv/dt|\le4\) puts each leaf of width \(2^{-d}\) in the guarded disk of radius \(2^{-d-1}\) at its midpoint. Each physical disk satisfies the same strict Gaussian, finite scalar, empirical mass and rotated-contour inequalities as the preceding complete arc (manifest ee3bc4e2166a96a9c6aacca14685f9d5374154a4). The auxiliary input is the published anchored shooting system, and the local proofs return the fine spatial interval profiles used by the physical inequalities. The accepted cell checker logs include the full margins.

Independently compare every consecutive fine shooting solution at the exact common arc point, with the initial and final point linked to the previously anchored canonical shooting sweep. The inclusion proof uses corrected shooting variables only at the initial-value endpoint, so different spatial meshes can identify the same full solution by IVP uniqueness. This verifies a common branch on the whole new arc. The minimum margin was 4.18414341606e-7, and the terminal margin was 2.34837130776e-5. The local physical expansion is uniform over the finite closed cover. Conjugation supplies the lower arc.

~~~sh
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_next_quarter.cpp -o dense_right_next_quarter
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_onward_seams.cpp -o dense_right_onward_seams
while read d j n m; do ./dense_right_next_quarter box 1 "$d" "$j" "$n" "$m" 1 || exit 1; done < dense_right_arc_45_64.txt
./dense_right_onward_seams 1 .703125 < dense_right_arc_45_64.txt
~~~

The canonical leaf record format is depth, index, spatial mesh, and scalar subdivision parameter. The supplied per-cell log includes stream status and complete checker output; each row exited zero. The exact tiling, including both endpoints, can be reproduced directly from that log by running the included extraction script with arguments dense_right_arc_45_64.log, 13/16 and any new local output stem. The separate seam command exited zero.
