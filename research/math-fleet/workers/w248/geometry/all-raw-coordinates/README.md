# A genuine signed sphere realizing every coordinate at every prime level

At every prime p there is an original signed sphere in SL₂(ℤ/p) on which the lower-left matrix entry takes **every** value, zero included. At every integer modulus n≥2 there is a single signed sphere on which zero and **every unit** are attained simultaneously. For the unrestricted unit sheets there is no exception at n=5. Here the matrices may have equal or opposite diagonal entries.

Write h(x) for distance with the original four signed letters and I(c) for the set of all signed heights of matrices with lower-left entry c. When c is a unit, the other two diagonal entries can be varied independently by left and right T-translations, and the determinant determines the fourth entry. Thus I(c) is an integer interval. Conjugation by diag(1,−1) preserves marked length and gives I(−c)=I(c).

For each unit t let m_t=min I(t), and let M be the largest of the m_t. For any residue c put

    x = [[t⁻¹+c,t],[c,t]],      y = xS = [[t,−(t⁻¹+c)],[t,−c]].

Both have determinant one. The four possible left marked neighbors of y have lower-left entry t or −t: left translations preserve it, and signed left rotations replace it by the signed top-left entry. The matrix y is not the identity. The predecessor along a shortest spelling therefore has height at least m_t, so h(y)≥m_t+1 and h(x)≥m_t. This proves max I(c)≥M for every residue, including every nonunit. For a unit c the interval I(c) starts at or before M; hence M belongs to all unit sheets.

For n>2, a shortest signed spelling of −T^k necessarily contains a signed rotation, since its diagonal differs from the diagonal of every pure translation. Cycle any initial translation run to the end. This preserves the group element because it commutes with T. Once a rotation comes first, cycle that single rotation as well. The resulting matrix is the conjugate of −T^k by either S or S⁻¹, which agree as conjugations because S²=−I is central. The resulting lower-left entry is k and the word has its original length. Thus min I(k)≤h(−T^k) for every k. In particular M≤A₋, where A₋=max_k h(−T^k).

Both signed translation circles have connected height images under multiplication by T. The positive circle contains heights zero and one. The negative circle contains height two, since −I=S² and −I is neither the identity nor a mark for n>2. Their height intervals therefore overlap or adjoin, and together cover every integer from zero to A₋, in particular M. All their matrices have lower-left entry zero. At n=2 the same conclusion follows directly at radius one, which contains S and T.

This argument does not require any special arithmetic of prime residues until the final observation that every nonzero residue at a prime is a unit. The lower-left coordinate of the single sphere M is then surjective.

The complete set I(0) need not itself be an interval: at several small levels its upper-triangular cells leave a hole. For a composite nonzero nonunit, max I(c)≥M and min I(c)≤A₋ do not in themselves show c is attained at M. The exact finite check records the full height mask for every residue and compares it with direct original sphere order and diameter.

The 219 complete levels 2 through 220 cover 490,753,710 signed matrices and 24,309 residue sheets. All 219 have a sphere attaining every residue, including every nonunit. At 49 composite levels the rank M by itself misses at least one nonunit; another common rank is required. The ten actual disconnected sheets are exactly residue zero at n=5,7,8,9,10,11,12,13,14,15. Every original order and diameter agrees with the independent signed sphere archive.
