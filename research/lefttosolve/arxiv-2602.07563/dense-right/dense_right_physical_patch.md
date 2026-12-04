# A physical zero-free neighborhood on the right arc at angle sixty degrees

For the balanced board and physical transform of the right-segment note, all sufficiently large ranks obey
\[
 F_k(u)\ne0\qquad\text{if}\qquad
 \left|u-\frac{1+i\sqrt3}{2}\right|\le 2^{-14}
 \quad\text{or}\quad
 \left|u-\frac{1-i\sqrt3}{2}\right|\le 2^{-14}.
\]
These closed disks cross the natural circle. They are disjoint from the newly proved truncated disk \(\Re u\le320/1049\). This assertion alone gives no conclusion in the region between those sets.

Put \(v=2u\). On the upper closed disk the same physical saddle is certified by the horizontally continued pressure checker in dense_right_tail_point.cpp. It links 128 overlapping disks from the imaginary axis to the test center, where the left physical branch supplies the initial identification. On the final spectral disk the nonzero interval enclosures hold throughout the spatial continuum. The complementary-gauge estimate permits rotation and supplies the infinite scalar tail. Along \(T=zT_*\), the relative-age inequality, first variation, and Gaussian estimate of the right-segment note apply with the shorter central window \([5/8,179/128]\). For \(z\in[179/128,53/32]\) use the rigorous two-bin maximum over the entire one-dimensional simplex in dense_right_tail_block_bound.md. On \([1/16,5/8]\cup[53/32,16]\) use the original one-pair estimate. On \(z<1/16\) and \(z>16\) use the elementary bounds of the right-segment note. These intervals meet at their endpoints and cover the full physical outer contour.

The empirical and scalar Gaussian argument now applies directly, uniformly for \(v\) in the upper spectral disk. After the nonzero normalization and \(\sqrt k\,T_*e^{k\Phi_*}\) are removed, the transforms converge uniformly to the nonzero Gaussian expectation. Its determinant bound is bounded away from zero uniformly on the compact disk. Hence the finite physical transforms stay nonzero throughout this disk for all sufficiently large \(k\). No winding inside the intervening part of the natural disk is needed. Conjugate symmetry gives the lower disk.

Both checks use the same pressure construction and normalization. The first program reuses the scalar and one-pair estimates from dense_right_outer_cert.cpp and the pressure profile from dense_right_tail_point.cpp. The second covers the missing scalar window and its two-bin mass integral. The source files dense_right_pressure_cert.cpp and dense_right_tail_two_bin.hpp must be available in the same directory.
~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_outer_point.cpp -o dense_right_outer_point
./dense_right_outer_point 4096 1 1.7320508075688772 0.000125 512
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_tail_point.cpp -o dense_right_tail_point
./dense_right_tail_point 4096 1 1.7320508075688772 0.000125 1.3984375 1.65625 99
~~~
The scalar inputs in the second replay are dyadic. The spectral center differs from \(1+i\sqrt3\) by less than \(10^{-15}\), e.g. by squaring the rational decimal endpoints. The supplied radius exceeds \(2^{-13}\) by more than \(2.9\times10^{-6}\), absorbing this shift. The first replay returned Gaussian margin 0.25194342685, far-tail margin 1.44470070475, cone margin 0.789784544201, and remaining one-bin tail margin 0.00764319106178. The two-bin replay checked all 99 closed scalar shells and gave an additional minimum margin larger than \(7.07\times10^{-5}\) after its own \(10^{-5}\) debit. These assertions concern only the indicated disks and sufficiently large ranks.
