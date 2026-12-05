# Two filled physical lobes on the balanced natural disk

For all sufficiently large matching ranks on the balanced \(2k\)-by-\(2k\) board, the physical transform \(F_k\) is nonzero on the closed set
\[
 \left\{u:|u|\le1,\quad \Re u\le288/337\ \text{or}\ |\Im u|\ge2071/6121\right\}.
\]
Use the previous closed truncation (manifest 96b101e59ec38b96c8f7bf3f355f0ce5fc1a6837) and the complete physical boundary through \(t=45/64\) (manifest 5585bd607f54b9698201b4c41ba49a02800609dd). The additional upper component is bounded by a subarc of that circle, part of the previous vertical chord, and a horizontal line segment. Its right endpoint is \(u=(5760+2071i)/6121\), its left endpoint \(288/337+(2071/6121)i\).

Parametrize the new horizontal segment in the doubled spectral variable by
\[
 v(s)=11520/6121+(576/337-11520/6121)s+(4142/6121)i,\qquad 0\le s\le1.
\]
A disk of half the derivative magnitude times dyadic cell width encloses the complete closed segment cell about its midpoint. The adaptive program verifies all the previous balanced physical inequalities on the resulting 37 accepted closed leaves. Their exact rational tiling is separately checked. The minimum post-debit Gaussian, remaining finite-shell and rotation margins exceed .00214420, .0000099999999 and .93349.

At the circular endpoint, compare the first local pressure enclosure with the canonical arc pressure at \(t=45/64\). At the other endpoint, the parameter of the previous vertical chord is exactly \(s_0=1-(2071\cdot337)/(6121\cdot175)\). Select a previously accepted covering leaf by integer inequalities for this fraction, reconstruct its correct fine spatial pressure proof, and compare its initial-value uniqueness disk with that of the last horizontal enclosure at the common spectral point. Every internal join and both endpoints passed, with minimum overlap \(8.9909336741\cdot10^{-6}\) and terminal overlap \(5.78955008963\cdot10^{-5}\). The prior physical arc is itself linked to its canonical endpoint. Consequently these three boundary pieces use a coherent pressure branch. Their principal saddle action, positive-real time factor and nonzero Gaussian homotopy give zero winding exactly as in dense_right_288_337.md. There is no pole on or inside this curvilinear triangle. The argument principle fills it, and conjugation gives the lower component. Combining with the prior truncation gives the displayed closed set.

~~~sh
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_horizontal.cpp -o dense_right_horizontal
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_horizontal_seams.cpp -o dense_right_horizontal_seams
python dense_right_horizontal_plan.py 5 > dense_right_horizontal_5.out
python dense_right_onward_extract.py dense_right_horizontal_5.log 1 dense_right_horiz_45_64
./dense_right_horizontal_seams 5 .703125 < dense_right_horiz_45_64.txt > dense_right_horiz_45_64_seams.out
~~~
The terminal seam checker reads the exact earlier leaf file dense_right_chord_9_16.txt. The compound replay exited zero.
