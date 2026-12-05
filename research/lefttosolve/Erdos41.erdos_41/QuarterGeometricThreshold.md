# A 5/4 cubic price on every dilated rank shell

Let an injective sequence of nonnegative integers have distinct multiset representations for sums of three entries. Put $A=512$, $B=511$, $J=32768$. For every positive integer $t$ there is a rank $i$ in
$$4t B^{131072}<i\le4t A^{131072}$$
with $4a_i>5i^3$, where the first rank is one. The argument only uses entries in this shell. For an infinite set this gives the upper bound $(4/5)^{1/3}$ for the counting liminf in the exact upstream statement. Erdős 41 asks whether that liminf is zero.

## Exact arithmetic

For offset $0\le d\le2000$ use the shift $s(d)$ from QuarterGeometricScalar. Write $E=8100$, $x=4d+6s(d)$, $y=2d+6s(d)$, and $m_0=1$, $m_d=2$ for positive offsets. The retained diagonals have total
$$Z=\sum_{d=0}^{2000}m_d(J-d-s(d))(B^xA^{E-x}+B^yA^{E-y}).$$
Every offset satisfies $B^{12s}(A^{12d}+B^{12d})\le A^{12(d+s)}$, $x,y\le E$ and $d+s<J$.
With $D_j=A^j-B^j$, exact integers satisfy
$$4D_4^4Z^2>5A^{2E}(8JD_4+16A^4)(JD_{12}+2A^{12}).$$
Both normalized sides have 145965 bits. Their difference exceeds 6709 parts per million of the right side. The ordinary geometric signal and noise also satisfy $4(HS)^2>5NC$.

The proof uses the finite packing estimate in CubicGeometricCertificate, the closed bin sums in GeometricBinLedger, and the scaling rule in GeometricDilation. The rank cuts, physical cuts, weights and test heights are $K_j=A^{4(J-j)}B^{4j}$, $T_j=K_j^3$, $W_j=A^jB^{J-j}$ and $G_j=W_j^6$. The smoothing width is $H=T_J$. The rank dilation $4t$ and physical dilation $5\cdot4^2t^3$ satisfy $4(5\cdot4^2t^3)=5(4t)^3$. A cubic cap on the whole shell would imply the finite necessary inequality and contradict the verified arithmetic.

## Reproduction

Run `node verify_quarter_geometric_scalar.mjs`. The script checks all 2001 offsets, both strict scalar inequalities, and the bit lengths. Its output is recorded with the source. Kernel receipts for the new Lean declarations are tracked separately.
