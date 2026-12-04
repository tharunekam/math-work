# A physical balanced arc patch at the 3–4–5 point

On the balanced \(2k\times2k\) family, the physical transform is nonzero for all sufficiently large ranks on each closed disk
\[
       |u-(4+3i)/5|\le2^{-14},\qquad |u-(4-3i)/5|\le2^{-14}.
\]
These disks cross the natural circle and are disjoint from the connected truncation \(\Re u\le160/281\). This result gives a new patch and does not by itself connect it to the pole or the prior truncation.

The upper target in the dilated variable is \(v=(8+6i)/5\). The rational natural-circle parameter is \(t=1/2\). Use the actual-denominator pressure solver with a coarse mesh of 1024 spatial cells. Track it from the physically identified imaginary point \(v=2i\) to the upper target along two consecutively tiled arc segments \([0,5/16]\) and \([5/16,1/2]\). The fixed \(2^{11}\) spectral intervals on each segment have dyadic endpoints, and the disk radii follow from \(|v'(t)|\le4\). Check coarse-ball containment at every adjoining endpoint, at the initial norm-four anchor and in the final prescribed spectral disk. The terminal overlap exceeds 0.01040. On that spectral disk an 8192-cell saddle enclosure is identified with the same coarse solution by direct inclusion of its inner a posteriori ball in the corresponding coarse uniqueness ball.

For every point of the spectral disk use the closed physical scalar contour in dense_right_joined_segment.md, the weighted empirical-age inequality in dense_right_age_anderson.md, and the sharp empirical exponential moment in dense_right_pole_pressure_bridge.md. The scalar rays satisfy \(\Re T_*>0\) and \(\Re((2-v)T_*)>0\), while the spatial \(\Re\beta\) is allowed to change sign. The small-scale interaction cost, signed ordered-pair factors and partial-cell pair corrections therefore matter. The central bound passes up to \(z=1.55078125\) on its upper side; elementary or projected one-bin and two-bin bounds cover all remaining compact scales and the complementary gauge controls both extremes. As in the earlier angle-sixty patch, the joint Gaussian prefactor is uniformly bounded away from zero on this compact spectral disk, giving physical nonvanishing directly for all sufficiently large ranks. Conjugation supplies the reflected patch. No argument principle on the intervening region is being used.

Use the same source dependencies as in the joined-segment note, with dense_right_ad_point.cpp as the main source. The following commands reproduce the two checks.
~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_ad_point.cpp -o dense_right_ad_point
python -c 'for s in (2,1):
 for i in range(2048): print(s,11,i)' | ./dense_right_ad_point link
./dense_right_ad_point 8192 1.6 1.2 .000125 512 1
~~~
The first check returned pressure overlap 0.0104013157973. The second returned Gaussian margin 0.00541243476148, tail margin 0.0000767837391953 and ray-cone margin 1.00363296599; the projected one-bin routine was attempted on 695 shells and the two-bin optimizer on 101. The spectral center uses guarded binary64 decimal input; its displacement from the displayed rational point is less than \(10^{-15}\), and the input radius 0.000125 exceeds \(2^{-13}\) by more than \(2.9\times10^{-6}\). Logs are dense_right_ad_point_link.log and dense_right_ad_point_run.log.
