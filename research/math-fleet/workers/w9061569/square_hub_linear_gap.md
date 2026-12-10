# Linear improvement of the square hub concentration gap

G23, 2026-12-10. Strengthens square_hub_concentration.md, using the same notation and its exact graph ledger and second centered propagation. This is a new graph-level use of the exceptional vertices, not a new claim for the earlier parity argument.

**Theorem.** Let D>=10000 be even. A simple C4-free graph on N=D^2 vertices, of degrees in {D-1,D,D+1} and mean >=D, must have strictly more than (101/50)D vertices of degree D.

Proof. Suppose m<=101D/50. The prior centered Cauchy inequality and m<=3D, D^2-m>=D^2/2 give delta<=2D, as in square_hub_concentration.md. With B=S+Q>=0, write B0=m(D+3)-2D^2. Then
    B=B0-(3D+4)delta+delta^2<=B0-D delta
    B0<=D^2/50+303D/50<=21D^2/1000.
Thus B<=21D^2/1000, delta<=21D/1000. In particular delta<=m (the previous general ledger gives m>=D), so 2h0<=D^2. Recall t=h-h0, 4t<=B, P is the set of clean-high hubs in C, p=|P|.

**New exceptional-incidence estimate.** Let e=e_G(H minus T,P) be the number of ORIGINAL edges between the bad highs and the hub set. Every high, even a bad one, has y=-ell<=-1. Its C-neighbor count is (D+1+ell-d_M)/2. Therefore
    2e_G(H,C)>=(D+2)h-mD.
By the no-cross-hub theorem each clean high has precisely one hub neighbor, and the nonhub capacity estimate remains valid. Consequently
    2e_G(H,C)<=2h0+2e+(D+2)(l-p)+S/2,
    (D+2)p<=2h0+2e+mD+S/2.                 (F)
Here the - (D+2)delta term was discarded. Unlike the earlier concentration bound, (F) does not lose tD incidences.

For a bad high i let a_i be its number of neighbors in P. Since a distinct pair in P has codegree <=1,
    sum a_i(a_i-1)<=p(p-1)<=p^2,
    e^2<=t(e+p^2)
by Cauchy. This remains valid when t=0. Now 1600t<=9D^2 because 4t<=B<=21D^2/1000. It follows that
    e<=t+3Dp/40.
For example, if e>t+3Dp/40 then e(e-t)>(3Dp/40)^2>=tp^2 (also true at p=0), contradicting the previous inequality.

Use (F), 2t<=B/2, S<=B, 2h0<=D^2 and mD<=101D^2/50:
    (17D/20+2)p<=3041D^2/1000.
Since (17/20)(18/5)=3060/1000>3041/1000, we have p<=18D/5. In particular the hubs remain O(D) even though B and t can now be quadratic in D.

**Final contradiction.** From the earlier exact propagation (C) and (D),
    W>=D^2-m-B-(delta+4)p
     >=9034D^2/10000-1642D/100 >=9D^2/10,
    ||z||^2<=2B+3m<=43D^2/1000,
where the numerical estimates use D>=10000. Its Cauchy upper bound (E) now gives
    W^2 <= (43/1000)(18/5)(23/5) D^4
         =17802D^4/25000 < 81D^4/100.
The required lower bound gives W^2>=81D^4/100, contradiction.

Thus m>101D/50 for every even D>=10000. This replaces the sublinear growing excess in the preceding theorem with a uniform LINEAR excess, without assuming balanced classes. The numerical coefficient and threshold are conservative and not claimed sharp. The smaller D>=600 exclusion of m<=2D remains useful. The result applies to every actual high-mean three-class witness at the indicated square order (and thus the corresponding H2 bands for fixed offsets when the minimum-degree requirement is met). It does not address the unrestricted regular, wide-spread, or lower-mean cases, and is not universal forbidden-order nonexistence.

Six new scalar certificates are separately checked under the established pinned strict Lean workflow. The graph-level derivation remains mathematical, not fully formalized. No claim of external novelty.
