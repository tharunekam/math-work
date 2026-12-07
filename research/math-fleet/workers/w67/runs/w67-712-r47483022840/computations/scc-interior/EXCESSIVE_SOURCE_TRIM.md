# Deleting an arbitrary set of almost universal excessive vertices

Fix a finite positive stationary mixed square-cover model at threshold one and coefficient eight, with the same-side Hessian bounds. Take any set S of excessive vertices in A, of total weight s. For b in B write d_b for its outgoing mass to S and ε=Σ_b q_b d_b=Σ_{i∈S}p_i(B−U_i). Remove all of S, retaining the induced orientations and selected faces. Each remaining alternating square is still covered. Primes denote the resulting quantities. If all removed excesses are at least h>0, then ε≤W_A/h, where W_A=Σ_A p_i e_i(B−U_i).

The simultaneous deletion obeys

    0 ≤ P′−P ≤ 3sε,        0 ≤ Z′−Z ≤ ε,
    Σ_{v remaining}p_v |6I′_v−3(r′_v)²−8M′_v| ≤ 24ε.

Here P=3D+8M and I_v is the incoming residual moment. In particular exactly universal removed sources preserve both the score and every remaining stationary marginal. The approximate statements quantify the regime where the excess moment is supported on vertices close to universal. If P′≥1 is known for the induced graph this gives 1−P≤3sε. Near a vanishing score gap stronger information about the reduced model is still needed.

Choosing S to be all vertices with e_i≥h gives a predictable reduced mass. Put α=B−1 and 0<h<α. The discarded low-excess contribution to T_A is at most W_A/(α−h), because e_i(α−e_i)≥(α−h)e_i on e_i<h. On S one has ε=Σ p_i(α−e_i) and αs=T_A−T_low+ε. Consequently

    T_A−W_A/(α−h) ≤ αs ≤ T_A+W_A/h.

In particular h=α/2 yields |s−T_A/α|≤2W_A/α² and ε≤2W_A/α. Thus an extreme W_A→0 at bounded masses has a precise limiting reduction A′→A−T_A/(B−1), and the aggregate surviving stationarity error tends to zero. The remaining A excess is T′_A=T_low≤2W_A/α because its outgoing degrees retain their original values. Moreover −2ε≤P′−2Z′≤3sε since P=2Z originally.

## Score identity

Only B residuals change, from r_b to r′_b=(1−U_b+d_b)_+, increasing by at most d_b. Let M_SSB denote the total missing mass of faces containing two removed vertices, and M_lost=M−M′. In Σ_{i∈S}p_i M_i the faces in M_SSB are counted twice and all other lost faces once, hence M_lost=Σ_{i∈S}p_i M_i−M_SSB. Since r_i=0 on S, stationarity gives 8Σ_{i∈S}p_i M_i=6Σ_b q_b r_b d_b. Therefore

    P′−P=3Σ_b q_b[(r′_b)²−r_b²−2r_b d_b]+8M_SSB.

Each bracket lies in [0,d_b²]: when r_b>0 it equals d_b², and otherwise r′_b≤d_b. For i,k∈S the middle budget 8F_ik is at most three times their full opposite distinguishing mass. Sum over unordered pairs in S. At each b, the pairs it distinguishes have weight d_b(s−d_b), hence 8M_SSB≤3Σ_b q_b d_b(s−d_b). This cancels the squared part of the deficit-loss bound and gives 3sε.

## Marginal error on the induced graph

The B incoming residuals do not change because all removed A residuals were zero. For remaining i∈A, the increase in I_i is from changed B residuals only. Summing w.r.t. p_i yields Σ_b q_b(r′_b−r_b)U′_b≤ε: a residual can increase only at U′_b<1. The total increase of residual squares is at most 2ε since 0≤r_b≤r′_b≤1. Each lost face contains at most two remaining vertices, so Σ_remaining p_v(M_v−M′_v)≤2M_lost. Also 8M_lost≤6Σ_b q_b r_b d_b≤6ε. Combining the three contributions to absolute marginal change gives (6+6+12)ε. For threshold t>0 before rescaling, the last bound is 24tε.

For example one can reuse the square-completion charging inequality with an explicit error. Let e′_max be the largest surviving excess, and J′=Σ p_v e′_v I′_v. Then 8Q′≤8M′+6J′+24e′_max ε, since the endpoint charge is at most 8Σ p_v e′_v M′_v and residual and excess have disjoint supports. In addition 8M′≤2Z′−3D′+3sε. For either missing-face type the stationary expression changes by at most 16ε: the separately summed A and B marginal errors enter its eight-scaled identity with coefficients −2/3 and +1/3 in one order or the other. These statements track necessary errors if a stationary certificate is applied after deletion.

Run `node verify_excessive_source_trim.mjs`. The diagnostic forms actual missing-face covers and all eligible excessive deletion sets in weighted orientations through 3×4. It checks the exact identity with the removed marginal error restored in arbitrary examples, and checks the stronger conclusions whenever their respective Hessian and stationary premises hold. It covers 108,613 deletions, 96,393 passing the relevant pair-direction test and 34,917 having exact removed marginals.
