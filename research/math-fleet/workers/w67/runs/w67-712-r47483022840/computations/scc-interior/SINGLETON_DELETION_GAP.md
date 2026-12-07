# Deleting arbitrary rows from a stationary support

Normalize the threshold to one and let P=3Σp_v r_v²+8M for a finite weighted bipartite orientation with selected square-cover faces, r_v=(1−U_v)_+, e_v=(U_v−1)_+, limiting positive weights p_v≤1 and M the sum of face-weight products. Write g_v for the face marginal and I_v=Σ_{u→v}p_u r_u. For an arbitrary subset S of one part let d_b=Σ_{i∈S:b→i}p_i at each opposite vertex. Write M_SSB for the mass of selected faces with two vertices in S. Deleting S and restricting its cover gives the exact identity

    P′−P=3Σ_b p_b(d_b−e_b)_+²+8M_SSB−Σ_{i∈S}p_i(3r_i²−6I_i+8g_i).

It extends the excessive-vertex identity of EXCESSIVE_SOURCE_TRIM.md to vertices of every residual type. All remaining same-side residuals are unchanged. The opposite residual at b becomes (1−U_b+d_b)_+, and its squared increment is 2r_bd_b+(d_b−e_b)_+², directly in the cases U_b≤1 and U_b≥1. The removed own variance is 3Σ_{i∈S}p_i r_i². Counting lost selected faces by removed incidences gives M_lost=Σ_{i∈S}p_i g_i−M_SSB. Finally Σ_b p_b r_b d_b=Σ_{i∈S}p_i I_i. These identities prove the formula even off stationarity.

At a stationary point the last sum vanishes. For one deleted vertex i the exact change is

    Δ_i=3Σ_{b→i}p_b(p_i−e_b)_+².

At a support-minimal violation P=2Z<1, either unchanged opposite mass exceeds one; the restriction obtained by deleting a single vertex therefore has score at least one. In particular δ=1−2Z≤Δ_i for every i in either side. For a general stationary point without this minimality premise one can instead bound at least one deletion increment. Divide the singleton formula by p_i and sum over all vertices. Since (p_i−e)_+≤p_i and Σ_{i:b→i}p_i=U_b,

    Σ_i Δ_i/p_i ≤3Σ_b p_b U_b=3AB.

Clipping gives a second bound because (p_i−e)_+≤p_i(1−e)_+. Hence

    Σ_i Δ_i/p_i ≤3Σ_b p_b U_b(1−e_b)_+² ≤3[L−Z−Σ_b p_b min(1,e_b)],

where L=A+B and Z=Σp_v r_v. For U_b≤1 the pointwise summand U_b equals 1−r_b. For 1≤U_b≤2 it is (1+e_b)(1−e_b)²≤1−e_b, and for U_b≥2 both sides vanish. By weighted averaging, at least one Δ_i is bounded above by the smaller displayed budget divided by Σ_i 1/p_i. At a support-minimal violation the same upper bound holds for δ. In particular

    (1−2Z)(n_A²/A+n_B²/B) ≤ 3 min(AB,L−Z−Σp_v min(1,e_v)).

Two applications of Cauchy show Σ_i 1/p_i ≥ n_A²/A+n_B²/B ≥ (n_A+n_B)²/L. The exact singleton test is stronger when the orientation and individual weight boxes are available. The statements give a quantitative necessary condition for each finite minimal support and do not rule out arbitrarily small positive score gaps.

Run `node verify_singleton_deletion_gap.mjs`. The diagnostic recomputes scores and face marginals on weighted orientations and every one-sided deletion subset, retaining the full off-stationary correction. It checks the two global budgets independently from all singleton changes.