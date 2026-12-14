# Exact Steiner profile-rate refinement

Use the explicit STS(9) and STS(13) from the previous shadow envelope, fixed optional profiles, and the strengthened pair-normalized criterion. The design histogram is exact: n_3=choose(q,3)-m, b_1=mr, b_0=choose(q,4)-mr, m=choose(q,2)/3. The mixed mass formula and clock integrals are as previously proved. Starting from the pinned partition rates multiplied by 10000, two deterministic coordinate sweeps try floor(rate*4/5), floor(rate*5/4), floor(rate*2/3), floor(rate*3/2), accepting only a strict directed interval improvement. Each candidate is positive integral; clock-scale invariance reproduces both previous floors. The replay uses the signed rational expansion at 65 digits; every interval is directed, then rounded to 50 digits. Both new floors strictly exceed the preceding ceilings. All comparisons remain within the lower construction.

- r=6, q=9: 64 trials, 12 accepted, floor 56287267274162122766392514801947938398905495061680/10^50. The strengthened Steiner strict signs also hold at the final rates, so the global omitted-triple optimum is closed at these rates as well.
- r=10, q=13: 312 trials, 50 accepted, floor 64778861336216963753543796937025323232756646091187/10^50. The strengthened Steiner strict signs also hold at the final rates, so the global omitted-triple optimum is closed at these rates as well.

No assertion of global clock-rate optimality, catalogue-best bound, unrestricted exact density or kernel credit.
