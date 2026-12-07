# Five equal vertices on the double-face side suffice at coefficient two

Assume the ABB faces hit every directed square and that \(B\) consists of five vertices of common weight. The number and weights of the vertices in \(A\) are arbitrary. Then \(t^3-(t-L)_+^3\le3D_t+2M\) at every threshold. Six equal vertices in \(B\) already admit a counterexample.

For the proof scale \(t=1\). Small total mass and the case \(A,B\le1,\ L\ge1\) follow from the Jensen estimates in SHARP_ONE_TYPE_BLOCK.md. A hypothetical violation at \(L>1\) can be clipped at weight one, preserving equality of the five \(B\)-weights, its selected cover, and the strict violation. The common weight is now \(0<w\le1\). Whenever \(5w<1\), only \(A\ge1\) still requires attention. Write \(\mu=3(1-5w)_+^2\). Then \(\mu A\ge\mu\) in all outstanding cases.

Sort \(B\) in nondecreasing order of outgoing mass, and label it \(0,\dots,4\). An \(A\) row of weight \(p_a\) has flagged set \(E=\{i:b_i\to a\}\), size \(k\), and inversion count \(J(E)=\#\{i<j:i\in E,j\notin E\}\). The minimum pure ABB cover is exactly the sum of \(p_a w^2 J(E)\). For any nonnegative charges \(q_i\) satisfying all 32 inequalities
\[
 w\sum_{i\in E}q_i\le 3(1-(5-k)w)_+^2+2w^2J(E)-\mu,
\tag{1}
\]
sum (1) with weights \(p_a\). If \(V_i=U_{b_i}\), use \(3(1-V_i)_+^2\ge q_i(1-V_i)-q_i^2/12\), valid for all \(q_i\ge0\). Cancelling the flagged contributions gives
\[
3D_1+2M\ge\mu A+w\sum_i(q_i-q_i^2/12)\ge\mu+w\sum_i(q_i-q_i^2/12).
\]
The included rational witness gives a different fixed vector \(q_i\) on each of 185 intervals covering \([0,1]\). All interval endpoints and charges are rational. Every break of a positive part is a chart boundary, so both (1) and the objective bound are univariate quadratics on each chart. The verifier checks their endpoints and any minimizing interior vertex using exact integer fractions. All 5,920 row inequalities pass, and the least objective gap above one is \(746425559/819200000000000\). Run `node verify_five_equal_prices.mjs` beside its JSON chart file. This is an exact native certificate.

For an arbitrary mixed cover with these same five B vertices, suppose all A weights are at least \(w\). Each AAB face can be replaced with at most four ABB faces. For each square it covers the cheaper replacement costs no more than the old AAB face, by WEIGHTED_COVER_PRICES.md. Therefore \(C_B\le M_{ABB}+4M_{AAB}\), and the pure bound gives \(F\le3D_t+2M_{ABB}+8M_{AAB}\le3D_t+8M\). In particular **every globally uniform \(5\times n\) orientation and mixed square cover works at coefficient eight**. For \(t=0\) the claim is immediate, and clipping does not affect the order comparison between the A weights and the common B weight.

## Six equal B vertices fail at two

At integer threshold 96, take six \(B\) vertices of weight 18 each; give \(A\) weights \(65,71,77,83,89,95\). Direct \(b_i\to a_i\) for matched indices only and all remaining edges from \(A\) to \(B\). The selected pure ABB faces are exactly \(b_i\to a_i\to b_j\) for \(i<j\). Each of the 15 alternating squares is hit. The row and column margins yield \(D=56268,\ M=354780\), whence \(3D+2M=878364<884736=96^3\), or \(8133/8192<1\) after normalization. No original Erdős theorem is contradicted. The core Lean example formalizes the path cover and the exact integer witness separately from the native five-vertex proof.
