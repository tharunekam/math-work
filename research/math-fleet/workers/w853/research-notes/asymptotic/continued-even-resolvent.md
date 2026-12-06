# Continued enclosure of the reflection-even scale derivative

Use natural-even-resolvent.md with the same raw matrix T, raw row sums r in [lo,hi], and scaling V(u) T V(u) 1=(1-u)r+u1. Put d=v-1, C=m(TV(a)+a_edge), A_4≥mean a^4, and let H bound every n sum_j (T_ij-r_i/n)^2. That note proves the reflection-even resolvent bound, the raw norm estimate, the signed total-mass identity and the centered-row estimate. Here we propagate them through 64 closed subintervals of the target u.

At the start of each interval retain the preceding norm bound D≥||d||_2 and pointwise bounds. Enlarge its scale interval by .05 on both sides and suppose the resulting [l,h] holds up to a time u. Then, throughout this part of the step,

    kappa=(h²/lo)(lambda_even+sqrt(2 A4 q/n)),
    ||d(u)||_2 ≤ D + (1/64) h ||r-1||_2/[lo(1-kappa)] = D'.

Let s=j/64 be the right endpoint of the step, t=max(1-l,h-1), and set

    P=t Cq + hi (D')²/2,  M=P+s m²q/2,  e=sqrt(H/n) D'/lo.

The earlier signed total-mass identity gives -M≤sum d≤P, now keeping u≤s in the forcing term. The scaling equation in each row is v_i=(1+u(1/r_i-1))/(1+(Td)_i/r_i). Thus its scale at every time in this step is enclosed by

    (1+s(1/hi-1))/(1+P/n+e) ≤ v_i ≤
    (1+s(1/lo-1))/(1-M/n-e).

If the newly obtained interval is strictly interior to the proposal and the resolvent and lower denominator tests pass, continuity precludes a first exit. The whole closed step is proved. One may then refine inside this certified step three more times, starting each calculation of D' with the bound at the preceding step. The script records the maximum of all step upper bounds and the minimum of all step lower bounds. Each norm bound increases with cumulative step count. If any strict bootstrap fails, the script returns no new bound, and the already established static enclosure remains available. All operations are rational apart from upward integer enclosures for square and cube roots. This continuation concerns the auxiliary scale target only; the ordinary capacity interpolation still uses its established uniform endpoint code.

The pointwise starting values and inequalities valid on a whole preceding step also apply at its right endpoint, which justifies the next proposal. In the first step v(0)=1 and d(0)=0. All uniform estimates use the smallest order for inverse powers and the upper edge of each displacement cell.
