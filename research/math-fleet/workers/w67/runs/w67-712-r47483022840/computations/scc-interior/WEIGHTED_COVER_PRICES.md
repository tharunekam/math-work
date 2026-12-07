# Mixed-cover conversion with arbitrary vertex weights

Let \(A,B\) denote full part weights and let \(\mathcal C_{AAB},\mathcal C_{ABB}\) be the given square-hitting families. For \(F=(a_1,b,a_2)\in\mathcal C_{AAB}\), write \(p_F=p_{a_1}p_b p_{a_2}\) and \(H_F\) for the mass of B vertices completing it to an alternating square. Then
\[
 C_B\le M_{ABB}+\sum_{F\in\mathcal C_{AAB}}p_F\,H_F/\max(p_{a_1},p_{a_2}).
\]
A completing vertex \(b'\) produces two possible ABB faces with weights \(p_b p_{b'}p_{a_1}\) and \(p_b p_{b'}p_{a_2}\). Mark the lighter one. Its weight is \(p_Fp_{b'}/\max(p_{a_1},p_{a_2})\). Mark all such replacements, retain the initial ABB faces, and count repeated marks at most once. This gives an ABB-only hitting family and the stated bound. The AAB-only counterpart follows by interchanging parts.

For at least two positive weights in each part let \(a_1\le a_2\) and \(b_1\le b_2\) be their two smallest weights (with multiplicity). Define
\[
 d_A=(A-a_1)/a_2,\qquad d_B=(B-b_1)/b_2.
\]
Since \(H_F\le B-p_b\) and \(\max(p_{a_1},p_{a_2})\ge a_2\) for distinct A endpoints, the replacement prices can be bounded by \(r=(B-b_1)/a_2\) and \(s=(A-a_1)/b_2\) in the two respective directions. The mixed-fraction calculation of MIXED_UNIFORM_PARTS.md then gives
\[
 \min(C_A,C_B)\le \tfrac12(1+\sqrt{d_A d_B})M .
\]
The factor is at least one, and the case where either directional price is at most one is handled directly by the corresponding cover. This holds with arbitrary positive weights; zero-weight vertices may be discarded.

Thus \(K_*(1+\sqrt{d_A d_B})\le16\) suffices at all thresholds for the coefficient-eight inequality. When \(d_A d_B\le36\) and both normalized full part masses are at most \(39/2\), the sharpened \(K=16/7\) result gives the same outcome. In using this last sufficient condition one may first clip each normalized coordinate at one: clipping preserves a putative violation on \(L\ge1\), and the small-total case is already settled. Equivalently one may check the effective sizes and full mass cap on the resulting weights.

In particular, if all but at most one vertex in each part have a common weight inside that part and that possible exceptional weight is smaller, then \(d_A=n-1,\ d_B=m-1\) independently of the two exceptional weights. Coordinatewise clipping preserves this pattern. Every mixed cover on \(7\times7\) with this weight pattern therefore satisfies the coefficient-eight inequality.
