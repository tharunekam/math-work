# Finite changes to the 218-defect signing

Let \(T=10080\). The supplied signed weight-one block \(A\) and height-two product block \(P\) satisfy \(DP=A\), where \(D=\prod_{w=2}^9(1-s_wX^w)\) and the signs in ascending order are \(+,+,-,+,-,+,-,-\). Padding \(P\) to length \(T\) gives 4,860 odd positions, 218 entries of magnitude two, and energy \(\sum P_i^2=5732\). The input certificate is height-two-218.json, blob f7a57c3d3a3071e4558839cd52b7af2045a796be.

Use either \(A/(1-X^T)\) or \(A/(1+X^T)\) for the first raw row. Allow arbitrary finite first-row changes. Allow each higher row eventually to follow its original geometric ratio, with either eventual overall sign. Exactly then its series is \(R_w(X)/(1-s_wX^w)\), where \(R_w(0)=1\) and all other coefficients of \(R_w\) are even. Set \(R=\prod_{w=2}^9 R_w\). Its degree is the sum of the last weighted transition degrees in the eight rows relative to their original geometric phases. For a modified geometric sign at weighted degree \(j w\), followed immediately by the original row, the transition back occurs at \((j+1)w\).

| Weight-one row | Every eventual height-two product has at least 218 defects per block on average if \(\deg R\) is at most | Eventual ternarity impossible if \(\deg R\) is at most |
|---|---:|---:|
| Periodic, first row kept exactly | 3120 | 3916 |
| Periodic, arbitrary finite first-row changes | 3067 | 3867 |
| Antiperiodic, arbitrary finite first-row changes | 2991 | 3857 |

For the first two rows the eventual blocks have period \(T\). For the third, two successive blocks give the stated average. With the stated unshifted first-row phase, eventual height at most two also forces the same defect positions in the two antiperiodic blocks. None of the three bounds assumes a limit on the number of higher-row transitions within the degree budget.

There is a separate bound with no restriction on the locations of transitions. In the relevant cyclic or negacyclic ring, suppose the reduced coefficient word of \(R\) has at most five nonzero entries. The same nonimprovement and nonternarity conclusions then hold with arbitrary finite first-row changes. For example this includes changing signs on as many as two disjoint consecutive runs in one higher row, wherever those runs occur. If one higher raw sign is changed at any multiplicity, the post-projection energy exceeds 23,755 per period in both variants. This includes an arbitrary finite first-row correction.

## Eventual spectra

Write \(\eta=1\) in the periodic case and \(\eta=-1\) in the antiperiodic case. With finite first-row change \(\Delta\), the modified series equals
\[
 \frac{P R}{1-\eta X^T}+\frac{\Delta R}{D}.
\]
The second term has only \(T\)-th roots as possible poles. If the result is eventually bounded, all remaining poles in this term are simple, since the first term is bounded and higher-order poles of a rational series violate radial \(O((1-r)^{-1})\) growth. The second term therefore contributes an eventual \(T\)-periodic integer word \(W\) whose Fourier modes are zeros of \(D\). Its coefficients are even since \(\Delta\) has even coefficients. The first term contributes the cyclic or negacyclic word \(Q=P R\bmod(X^T-\eta)\).

In the antiperiodic case the successive words are \(Q+W,-Q+W\). Their average energy is at least \(\|Q\|^2\). If both have height at most two, \(Q\) has height at most two. At an odd position \(Q=\pm1\), necessarily \(W=0\). At an even position \(Q=0,\pm2\), only \(Q=0\) permits nonzero \(W\). Thus the two defect sets coincide. In the periodic case with variable first row project away all root modes of \(D\). Write \(\Pi\) for this orthogonal projection. The eventual energy is at least \(\|\Pi Q\|^2\). With fixed first row use the identity projection. A height-two product has energy \(4860+4k\) per period, where \(k\) is its defect count, since every signed product has the fixed ordinary partition parity. An eventually ternary product has energy exactly 4860.

## Certified Gram inequalities

For the chosen projection and twist let \(g_j=\langle \Pi P,\Pi X^jP\rangle\), where multiplication is modulo \(X^T-\eta\). In the projected case the rational \(g_j\) are computed as integers after multiplying by \(T\). For each pole order \(d\) of \(D\), accumulate \(m_a=\sum_{n\equiv a\bmod d}P_n\). The removed integer contribution to \(Tg_j\) is \(\sum_{a,b}m_a m_b c_d(j+a-b)\), where \(c_d\) is the Ramanujan sum. The pole orders are \(1,2,3,4,5,6,7,8,12,16,18\).

Put \(G=(g_{|i-j|})_{0\le i,j\le d}\). For a nonconstant multiplier its leading coefficient is a nonzero even integer. Therefore \(G-\lambda e_de_d^\top\succ0\) gives \(\|\Pi Q\|^2>4\lambda\). Use \(\lambda=1433\) for nonimprovement and \(\lambda=1215\) for excluding ternarity. The inequalities for the two endpoints in each table row are certified using integer arithmetic. They apply to lower degrees by the trailing principal submatrices. The next degree in each case has a trial predictor below that threshold. This last observation concerns the Gram argument only.

The constant multiplier requires separate treatment. In the projected cyclic case the removed energy is \(5732-57311688/10080<47\). A nonzero integer \(W\) supported on the at most 44 Fourier modes of \(D\) must have at least \(T/44\) nonzero time positions. This follows by applying Cauchy–Schwarz to Fourier inversion at each position and summing. Thus \(\|W\|^2\ge T/44>4\cdot47\), and \(\|P+W\|^2\ge\|P\|^2+\|W\|(\|W\|-2\sqrt{47})>\|P\|^2\). The other two cases follow directly. The same reasoning covers reduced constant multipliers \(\pm1\) in the sparse version. Larger odd constants have greater projected energy.

For the sparse bound the verified maximum off-diagonal correlation is at most \(0.21g_0\), including all twisted shifts. If \(R\) has \(m\in\{2,3,4,5\}\) nonzero residues, exactly one is odd. Its squared coefficient norm is at least \(1+4(m-1)\). Gershgorin's theorem gives energy at least \(g_0(1-0.21(m-1))(1+4(m-1))>5732\). A single sign flip has multiplier \(1-2s_w^jX^{jw}+2s_w^{j+1}X^{(j+1)w}\). The verifier evaluates its three-term energy for every possible residue and phase.

## Integer check of the prediction bounds

The checker uses a fixed integer scale \(q=2^{256}\). At stage \(k-1\), the integer predictor \(a_0,\ldots,a_{k-1}\) has \(a_0=q\). Compute \(E=\sum_i a_i g_i\) and \(h=\sum_i a_i g_{k-i}\) exactly. Subtract \((h/E)\) times the reversed predictor shifted one place, truncating each subtraction term to an integer and keeping the constant \(q\). Without truncation the correlation with lag \(k\) vanishes. Interior correlations are differences of two previous interior correlations with coefficients \(1,-h/E\). Since all \(|g_i|\le g_0\), an unscaled bound \(r\) for every interior correlation updates safely to
\[
 r'=r+\lceil |h|r/E\rceil+k g_0.
\]
The program checks \(E>0\) at each step.

Form a unit lower triangular matrix \(S\) from all normalized predictors placed with their newest coordinate last. If \(R_*\) bounds all unscaled interior errors and \(B_*\) bounds all predictor coefficient \(\ell^1\) norms before normalization, each off-diagonal entry of \(S G S^\top\) is at most \(R_*B_*/q^2\) in absolute value. Each diagonal differs by at most that amount from its corresponding \(E/q\). Thus
\[
 \min(E/q)-(d+1)R_*B_*/q^2>\lambda
\]
certifies \(G-\lambda e_de_d^\top\succ0\) by strict diagonal dominance and \(S e_d=e_d\). The checker also bounds the squared norm of its final trial predictor from above. All tests use integers with explicit truncation control. Run node finite-edit-energy.js height-two-218.json and compare the output with finite-edit-energy.json.
