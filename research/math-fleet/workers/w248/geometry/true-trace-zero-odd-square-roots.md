# Removing every odd-modulus exception for the actual trace-zero descent

For **every odd \(n\)** and \(d\ge3\), all original signed trace-zero matrices of true rank \(d\) match by genuine bilateral generator steps into rank \(d-1\). The companion six-center argument covers the components with no square root of \(-1\). This note handles the remaining components when the congruence admits one or several such roots, including mixed CRT choices.

Work projectively, since a true trace-zero source and all of its neighbors at the relevant ranks lift to both signs as in the previous proof. Two trace-zero sources can collide by opposite right translations only if their common lower-left entry is zero (two is invertible). Each upper triangular trace-zero source has the form \(u\left(\begin{smallmatrix}1&k\\0&-1\end{smallmatrix}\right)\), \(u^2=-1\bmod n\), and conjugates \(t\) to \(t^{-1}\). It is outside the signed translations. A shortest spelling thus contains \(s\); move its trailing translation run to the front, reversing the run since the endpoint inverts \(t\). This produces a shortest spelling ending in \(s\). Assign all nonexceptional upper triangular sources a rotation predecessor. A right translation output from a source with nonzero lower-left entry never meets such an output unless it belongs to the exceptional conic already under consideration.

The only overlap between \(b-c=a\) and \(b-c=-a\) is \(a=0,b=c=u\) with \(u^2=-1\). A conic center with \(c=0\) has \(b=\pm a,\ a^2=-1\), in the same finite component. Likewise a midpoint and an inverse midpoint can coincide across the two conic orientations only when its lower-left entry and trace are zero, in which case it is diagonal with diagonal entry squaring to \(-1\). Thus, away from these components, the regular six-center proof goes through verbatim. It only requires these disjointness facts, not a nonsquare-root modulus globally.

Fix one root up to sign. Suppress its scalar factor \(u\) in the next matrix labels. Projective equality absorbs a simultaneous central negative. The complete special component has five trace-zero centers
\[
 J=\begin{pmatrix}0&1\\1&0\end{pmatrix},\
 U_{\pm}=\begin{pmatrix}1&\pm1\\0&-1\end{pmatrix},\
 L_{\pm}=\begin{pmatrix}1&0\\\pm1&-1\end{pmatrix}.
\]
Right multiplication by the exceptional order-three elements and conjugation by \(s\) give precisely these five. Distinct projective roots give disjoint components since a unit entry recovers the root up to sign. The common central midpoint is \(C=\mathrm{diag}(1,-1)\). The remaining four shared midpoints are
\[
 P=\begin{pmatrix}1&1\\1&0\end{pmatrix},\
 Q=\begin{pmatrix}0&1\\1&-1\end{pmatrix},\
 R=\begin{pmatrix}1&-1\\-1&0\end{pmatrix},\
 W=\begin{pmatrix}0&1\\1&1\end{pmatrix}.
\]
They form inverse pairs \(P,Q\) and \(R,W\) after reinstating \(u\). Conjugation by \(\mathrm{diag}(1,-1)\) exchanges the two pairs and preserves marked lengths.

Let \(j\) be the projective rank of \(J\). Since \(C\) is upper triangular trace zero its rotation predecessor is \(J\), so \(h(C)=j+1\). Hence every shortest spelling of the involution \(J\) begins and ends with a translation. Its two right translation neighbors \(W,Q\) have equal rank by reflection, so both have rank \(j-1\), as do \(P,R\) by inversion. The upper triangular \(U_+,U_-\) have rotation predecessors \(R,P\), respectively, so both have rank \(j\).

At \(j\ge3\) the outer shears \(C t^{2}, C t^{-2}\) must **both** have rank \(j-1\). Suppose otherwise. Reflection interchanges the two signed shears, hence neither descends from the corresponding \(U\). The only other translation neighbor of each \(U\) is \(C\), of rank \(j+1\), so \(U_+,U_-\) now have only a rotation right descent. Their involution symmetry forces every shortest spelling of \(R,P\) to start in \(s\). Every shortest spelling of \(Q\) begins with a translation by appending its last edge to \(J\). But \(Q=R t s\) projectively. If \(Q\) had a shortest spelling ending in \(s\), the length-\((j-2)\) prefix followed by \(t^{-1}\) would be a shortest spelling of \(R\). The prefix is nonempty, so the two initial-mark constraints contradict one another. On the other hand \(Q=P^{-1}\) does have a shortest spelling ending in \(s\). This proves the claimed descents. In particular \(h(u\,\mathrm{diag}(1,-1)T^{\pm2})=h(u\,\mathrm{diag}(1,-1))-2\) whenever \(j\ge3\), uniformly in the modulus and its CRT root. This two-step depth conclusion is independent of the total terminal population.

Now assign \(U_\pm\) these two separate right translation outputs. They are upper triangular, distinct since \(n\ge5\) is odd, and nonsymmetric. All other upper triangular trace-zero sources outside these special components were assigned rotations. Neither private shear can coincide with any symmetric shared midpoint. When a lower triangular \(L\) has rank \(j\), send it to its right rotation predecessor, \(W\) or \(Q\), and send \(J\) by a left translation to \(P\). In a different source rank, the \(L\)'s still use their true rotation predecessor if lower; otherwise their critical translation and rotation outputs both have the same rank \(j-1\) and cannot descend, hence their private translation must descend. Those private outputs have nonzero lower-left entry and are nonsymmetric. This finishes the assignment for every rank \(d\ge3\), including ranks different from \(j\) when \(j<3\). Original signed destinations follow by lifting the projective marks.

Together with the companion theorem, the only moduli still outside this trace-zero matching argument are even levels of 2-adic valuation one or two for which every odd prime factor is \(1\bmod4\). The result concerns the true trace-zero fiber at each rank; no division of the whole signed sphere by its trace distribution is assumed.
