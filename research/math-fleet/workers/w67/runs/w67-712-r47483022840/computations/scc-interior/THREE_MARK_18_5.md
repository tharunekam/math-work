# A three-mark part weighs more than 18/5

Assume a finite positive stationary support-minimal counterexample to the threshold-one coefficient-eight square-cover inequality. Let A have precisely three generic marks and B have five or six. Then A>18/5. The earlier exclusion A≤13/4 and the two exact five/six-mark bounds B≤2 leave 13/4≤A≤18/5, B≤2. The Euler inequality gives B>119/100 because 1+1/[2(18/5−1)]>119/100.

Use the proof of UNRESTRICTED_27_10.md with the following three substitutions. First, THREE_MARKS_ANY_HALF.md gives total marked weight at most two in A. Every positive A residual lies at a marked vertex, so D_A≥Z_A²/2 by weighted Cauchy.

Second, SIX_MARK_EXCESS_ATOM.md proves its rectangular resource bound W_small>(33/3200)(A−1) when the small part is at most two and its opposite at most 9/2. The rectangular proof does not use the mark count; its subsequent single-atom application does. Here use the weaker floors ω_A=0 and ω_B=(A−1)/100, giving T_B>1/100. Allow T_A and W_A down to zero. In the separated-price formulas u'_B=u_B, u'_A=u_A−η/[100(B−1)], and the constant correction using ω_Aω_B vanishes.

Third, at most seven B vertices have distinct nonempty three-bit signatures, so the centered incidence matrix has rank at most six. Write P=AB and V_A,V_B for the degree variances in DISTANCE_INTERACTION.md. With τ the squared Hilbert-Schmidt norm of the double-centered incidence remainder, the exact variance decomposition gives

    τ=(A+T_A−Z_A)(B+T_B−Z_B)/P−(V_A+V_B)/P.

The square lower bound includes the orthogonal interaction charge 4τ²/6 in addition to the degree and endpoint regression terms. For any ρ≥0, 4τ²/6≥8ρτ−24ρ². Subtract this linear lower estimate from the score difference. Since V_A=A(B−1)T_A−(T_A−Z_A)²+A X_A and similarly in B, it alters only the X coefficients and the outer constant. Consequently the same rational rectangle maxima apply. The marked price rows append the numerator of ρ in hundredths.

Run `node verify_three_mark_18_5.mjs` beside stationary_rectangle_verifier.mjs and three_mark_18_5_certificates.json. Nine rectangles exhaust this mass domain and the full residual/excess parameter ranges. The complete rational replay visits 24,959 nodes and 12,484 strict leaves, comprising 8,099 previous rational row checks and 4,385 finite-rank rectangle checks. The maximum depth is 19. The largest new outward upper is −5228807962082514/2^64. The receipt supplies every row. Larger-mass cases of both three-mark families remain open.
