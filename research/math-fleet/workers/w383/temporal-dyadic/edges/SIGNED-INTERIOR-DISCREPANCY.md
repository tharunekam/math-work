# Signed residual in matched block interiors

The neighboring-block mismatch bound in THUE-MORSE-CENTER-BLOCKS.md uses the triangle inequality. In a direct replay of the first 262144 genuine center bits every tested block width from 32 to 1024 has approximately half of its eligible neighboring pairs mismatched in interior parity. For N=256 there were 61688 mismatches among 123392 eligible pairs (30971 double-black and 30717 double-white pairs). The signed eligible discrepancy was 508; the absolute mismatch bound is 123376. Consequently the observed small discrepancy at these scales comes from cancellation between the two kinds of mismatch, and the sufficient small-absolute-mismatch criterion has no numerical support in this test. This finite calculation does not exclude sparsity at different asymptotic scales. The first 262144 stationary bits had 131389 black cells.

For a signed alternative write v_t(q)=(-1)^{I_q(t)} times the known Thue–Morse sign (-1)^{τ(q)}. Let H_{Q,N}(t)=Σ_{0≤q<Q}v_t(q). On the N−15 good offsets in each block H_{Q,N}(t) equals the observed signed column sum across q up to the single sign c(t). Cauchy–Schwarz gives

    |S(QN)|/(QN) ≤ 15/N + sqrt(Σ_good(t) |H_{Q,N}(t)|² / (N Q²)).

A sufficient root estimate is liminf_(k→∞) limsup_(Q→∞) of the displayed normalized second moment equal to zero, with N=2^k. This retains all signed cancellation even when the absolute mismatch frequency is one half. For Q=2^m the individual H/Q is the all-ones Walsh coefficient of the raw interior sign field q↦(-1)^{I_q(t)}, viewed on m binary digits. No control of these asymptotic coefficients has been proved. For arbitrary cutoffs L, first take Q=floor(L/N) at a fixed N, so at most N leftover bits do not affect the limit.

The adjacent script computes the ordinary orbit cell-by-cell in time with a packed exact spatial row, then extracts the numerical signed quantities by the proved-paper block identity. It does not recompute the raw interior motif parity at this larger horizon; independent raw parity checks are recorded in thue-morse-blocks-replay.json.
