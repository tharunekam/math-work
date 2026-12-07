# The cost of each missing type is bounded below at a violation

Use threshold one. In any candidate with \(A,B\ge1\) and \(3D+8M<1\), define \(M_a=M_{AAB}, M_b=M_{ABB}\) and \(W_B=\sum_{\{i,j\}\subset B}p_i p_j\). Then
\[
 M_a>1/(36B W_B)\ge1/(18B^3),\qquad
 M_b>1/(36A W_A)\ge1/(18A^3).
\]
The statement itself forces \(W_A,W_B>0\); if either vanishes the original strict violation is impossible.

Indeed (4) in SHARP_ONE_TYPE_BLOCK.md with \(K=6\) gives \(3D+6C_B\ge2\). Since \(3D+8M<1\) we obtain
\[
 C_B-M_b>1/6+(4/3)M_a+M_b/3 .
\]
By the completion bound in ONE_TYPE_BLOCK.md, \(C_B-M_b\le\sqrt{BW_BM_a}\). Both sides on the right of the strict inequality are nonnegative. Squaring gives \(BW_BM_a>1/36\). Use \(2W_B=B^2-\sum_jp_j^2\le B^2\). The other direction follows by part interchange. These estimates hold directly at the given weights under \(A,B\ge1\), and hence at every support-minimal stationary violation.

The full coefficient family also gives
\[
 C_B\ge 1/2-\sqrt{D/3},\qquad C_A\ge 1/2-\sqrt{D/3}
\]
when \(0\le D\le1/3\). For \(D>0\) substitute \(K=6\sqrt{3D}\le6\) into \(3D+K C_B\ge K/2-K^2/36\); for \(D=0\) take \(K\downarrow0\). This retains information when the proposed violation has particularly small variance.
