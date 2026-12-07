# The closed balanced natural-disk truncation through 288/337

For all sufficiently large ranks \(k\), the physical transform \(F_k(u)=\mathbb E\exp(4ku C_k)\) for the minimum size-\(k\) matching cost on the independent standard-exponential \(2k\)-by-\(2k\) board is nonzero throughout
\[
 \{u:|u|\le1,\quad \Re u\le288/337\}.
\]
Use the preceding closed truncation through \(\Re u=4/5\) (manifest b61e7121ac359fca51a03f66a6abbb5273848c5c). The missing strip is bounded by that chord, the new vertical chord, and two natural circle arcs parametrized by \(1/2\le t\le9/16\). The upper endpoint of the new chord is \(u=(288+175i)/337\). Both arcs are part of the longer complete canonical physical arc through \(t=21/32\) (manifest 3024b8e31c03b3eb7fb72d40863b437690c9ec21). Its physical enclosures are explicitly linked to the canonical pressure curve at the new endpoint by the 16-cell prefix replay accompanying this proof.

On the upper half of the new chord use \(v=2u=(576+350i(1-s))/337\), \(0\le s\le1\). The guarded spectral radius is \((175/337)2^{-d}\) on a dyadic cell of depth \(d\). The supplied 321 accepted leaves exactly tile the closed chord, as checked by rational endpoint arithmetic. All Gaussian, empirical, scalar-tail, principal-cut, and positive ray-rotation inequalities are verified separately on every whole closed cell using the existing physical saddle and finite-mass estimates of dense_right_four_fifths.md. The adaptive driver retains the full output from every attempt, including coarse failed cells which are completely replaced by their accepted subdivisions. The final selected-cell log contains the successful output of every leaf.

Compare each adjacent pair of fine spatial shooting solutions on the actual common spectral point. Start at the already identified upper endpoint of the new chord and end by comparing the last enclosure with its complex conjugate on the positive real axis. When necessary the verifier first certifies an additional point-centered fine solution and includes it independently in the two adjacent initial-value uniqueness disks. The minimum post-debit Gaussian, finite-tail and rotation margins are 0.0019994268845, 8.3241923663e-07 and 0.6982506529. The separate seam run passed all 321 leaves, including 33 intermediate point proofs. Its minimum overlap was 2.28380248426e-7 and its real conjugate overlap was 3.47599979566e-6. The resulting branch is coherent along the full boundary of the strip, including conjugation.

The winding proof of dense_right_four_fifths.md now applies on this new closed strip. The holomorphic action uses the same principal logarithm of \(E(0)\) on all physical upper and lower cells and the positive-real time factor has zero winding. The joint Gaussian factor is nonzero throughout its continuous scalar-dilation homotopy, while the external normalization is independent of the spectral mark. Uniformity over the finite compact boundary gives zero winding for \(F_k\) for every sufficiently large \(k\). There are no poles for \(\Re u\le288/337<1\). The argument principle fills the strip, and joining it with the old closed truncation gives the conclusion.

~~~sh
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_onward.cpp -o dense_right_onward
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_onward_seams.cpp -o dense_right_onward_seams
python dense_right_onward_plan.py 3 > dense_right_onward_3.out
python dense_right_onward_extract.py dense_right_onward_3.log 1 dense_right_chord_9_16
./dense_right_onward_seams 3 .5625 < dense_right_chord_9_16.txt > dense_right_chord_9_16_seams.out
./dense_right_onward_seams 1 .5625 < dense_right_arc_9_16.txt > dense_right_arc_9_16_seams.out
~~~
