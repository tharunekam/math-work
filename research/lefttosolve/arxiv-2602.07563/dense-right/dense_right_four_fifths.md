# The physical balanced truncation through four fifths

Let \(C_k\) be the minimum cost of a size-\(k\) matching on the \(2k\)-by-\(2k\) board of independent standard exponential entries. There is \(k_0\) such that, for all \(k\ge k_0\),
\[
 F_k(u)=\mathbb E\exp(4kuC_k)\ne0
 \quad\text{on}\quad \{|u|\le1,\ \Re u\le4/5\}.
\]
The verification includes the intersections of the circular boundary with the new chord.

Use the previously proved closed truncation through \(160/281\) (manifest 49fc9f4d011cdcb9f6f38404a38ed62481d21135), and work in \(v=2u\). The boundary of the remaining curvilinear strip consists of the old chord, two natural circular arcs \(v=(4t\pm2i(1-t^2))/(1+t^2)\), \(5/16\le t\le1/2\), and the new chord \(\Re v=8/5\). The complete two arcs are proved in dense_right_forward_arc.md (manifest ee3bc4e2166a96a9c6aacca14685f9d5374154a4). It remains to close the new chord and compute the winding.

The new upper half-chord is \(v=8/5+(6i/5)(1-s)\), \(0\le s\le1\). A dyadic interval of width \(2^{-d}\) lies in the guarded spectral disk of radius \((3/5)2^{-d}\) about its midpoint image. All 235 dyadic leaves, including their endpoints, have been verified. The integer dyadic endpoint comparison in the driver checks full tiling without relying on decimal rounding.

In each disk use the direct, physically anchored pressure shooting construction from dense_right_pole_pressure_shoot.md. The fine physical checker uses its per-spatial-cell time density, real-action lower bound, and nonvanishing cut test for \(E(0)\). Apply the scalar/empirical central bound, complementary single-site bounds, and finite mass-conditioned tail comparisons exactly as in dense_right_shoot_physical_patch.md (manifest db77f50958a105a3a84354c477231482464912b2). The scalar extreme estimates retain uniform integrable tails. Every comparison is strict over its full closed cell. Minimum post-debit Gaussian, finite-tail and ray-cone margins across the chord are respectively greater than .00202482, .00000285786 and .83547.

**Identifying the physical branch.** Start with the end of canonical upper-arc shooting cell 1023/2048, whose parameter disk contains \(t=1/2\) and whose pressure is already identified on the verified circular arc. Compare each consecutive pair of fine spatial shooting enclosures at the exact common seam of their spectral cells. The initial-value inclusion of the shooting proof works in either direction. Where neither direct inclusion has sufficient slack, certify an additional shooting solution on a disk about that same seam and show that each of the two incoming solutions agrees with this third solution by the same inclusion test. The resulting strict comparisons establish agreement locally in the spectral parameter. At the real endpoint compare the last certificate with its complex conjugate, conjugating both its initial value and its affine spectral sensitivity. The combined seam checker passed with 30 intermediate seam proofs, minimum margin .000000257389534367, and terminal conjugation margin .0000387833770334. Reflection now continues exactly the same saddle around the lower boundary.

**Winding.** All pieces agree with the pressure already used on the old chord. On the entire boundary the scalar action has the continuous single-valued value
\[
 \Phi_*=-T_*-\log E(0)-\tfrac12\int_0^1\beta(r)(1-r)(1-2y(r/2))\,dr .
\]
Here the tested cut exclusion permits the principal logarithm of \(E(0)\) throughout, and \(\Re T_*>0\) gives zero winding for \(T_*\). The physical external normalization is independent of the mark. The joint saddle expansion is uniform on this finite compact boundary cover. After division by the external normalization and \(\sqrt k\,T_*e^{k\Phi_*}\), the transform converges there to the nonvanishing Gaussian multiplier. Its continuous homotopy to the unit expectation has zero winding by the finite-dimensional determinant and uniform-integrability argument in the joint Gaussian lift (19528c8c98cf3ddfb679b12771544b81e6028707). Consequently the physical boundary winding is zero for all sufficiently large \(k\). The transform is holomorphic through the strip and its boundary since \(\Re u\le4/5<1\); the argument principle excludes interior zeros. Combining the strip and old truncation gives the displayed result.

**Reproduction.** Use the same guarded IEEE binary64 conventions and dependencies as the arc and shooting patch. The leaf records are depth, index, physical spatial mesh and scalar subdivision parameter. The separate seam binary rebuilds each exact fine pressure proof using that record. Run
~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_closed_chord.cpp -o dense_right_closed_chord
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_closed_chord_seams.cpp -o dense_right_closed_chord_seams
python dense_right_closed_chord_final.py > dense_right_closed_chord_final.out
~~~
The full per-cell output is dense_right_closed_chord_final.log. The separate seam output is dense_right_closed_chord_seams.out.
