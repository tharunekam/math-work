# Rare supplying parents in the high terminal height tail

Continue the second-moment escape branch of second-moment-signed-height-dichotomy.md. At its selected horizons let h=h_X, S=S_{U,>h}(X)>0, a=a_X→0 and ρ=ε_X/L_X→0. The preceding theorem gives J_full,>h≤ρ S and D^*_{a,>h}≥(1−ε_X)S. In particular D^* keeps the actual pair exclusions of that theorem. Then the following hold for the full original U weights.

* For every fixed β>0, S_{U,>(1+β)h}(X)≪_β ρ S eventually. Thus a proportion tending to one of this high terminal tail is in [h,(1+o(1))h], with the relative upper endpoint chosen by diagonalization.
* The starting parents of its D^* edges belong to the original eligible list through X and have combined U weight O(ρ S). Every one has r_A≥(2−o(1))h.
* Put K=ρ^(−1/3) and R=exp(exp(sqrt K)). Up to o(S), the selected high terminal U mass is supplied by the union of two disjoint classes of actual surviving edges. The first has 0<v<1/K. The second has v>R and its parent has reciprocal sum greater than K over its own actual surviving high children with R<v<T_A^a and T_m≤X. In particular, even without any condition on the preceding prime, neither the bounded-offset edges nor positive-offset families with uniformly bounded reciprocal row sums can supply a positive part of this terminal tail.

The statement concerns the original mass of a high tail, which can be small relative to S_U(X). Passing the size test in the second class does not establish that the indicated extreme prime rows occur frequently enough. The two alternatives are a remaining arithmetic obstruction.

## Full-model lower supply

For r_A>(1+β)h take d=min(β,1) and real offsets T_A^(1−d/4)≤v≤T_A^(1−d/8). The root full model includes the complete interval for T_A sufficiently large. Its lower arithmetic cutoff is bounded on sufficiently large original eligible parents because e_A≫1/log T_A and log(4AT_A)≥log T_A. On the interval u=log T_A/log(pT_A/v)≥1/(1+d/4)+o(1), uniformly, so r'(p)=(r_A+log p/log T_A)u exceeds h. The modeled quotient k_A(p) is bounded below by a positive constant times 1/v; e.g. u≥1/2 eventually and the height ratio (c+r')/(c+r_A)≥u, with c=1/4. Integration against dp/log p supplies at least c_β U_A to J_full,>h since log p=log T_A+O_x(1). The starting labels below any fixed T_A have bounded largest prime and hence bounded r_A, so are absent eventually as h→∞. Summing original parents proves the first assertion. The absence of a horizon cutoff on modeled children is essential here.

On a surviving incoming edge with v<T_A^a, p=1+xT_A+v<T_A for large T_A. Thus P⁺(A)<p<T_A, T_A<T_m≤X, and the parent is in the original set. Its height satisfies

    r_A = r_m z_m/z_A−log p/z_A ≥ h[2−a−O_x(1/z_A)]−1−O_x(1/z_A).

The contributing starting T_A tend uniformly to infinity since bounded T_A bounds p and all primes of A, hence bounds terminal r_m in a root-eligible positive finite-derivative shell. At bounded T_A there are in fact only finitely many such prime patterns and hence terminal heights. Taking β=1/2 in the first assertion bounds the total U of even all possible supplying parents by O(ρ S).

## Charging the actual offsets

On these edges U_m/U_A≤C_x/v uniformly in all heights. A given eligible parent has at most one prime at positive offset below 1. Those with 1/K≤v<1 therefore cost O(K U_A). For 1≤v≤R, interval Brun–Titchmarsh on dyadic offsets gives the uniform upper bound Σ 1/v≪1+log log(3R)≪1+sqrt K. This prime bound is uniform even if R exceeds T_A^a, since the extension of the positive interval is an upper bound. Among the remaining actual edges at each parent, those parents whose own reciprocal sum on the indicated high surviving children is at most K cost O(K U_A). Hence all discarded edges from these three classes weigh O(ρ K S)=o(S), establishing the asserted alternatives. Every charge uses distinct ordered roots and their complete genuine child sums.

For comparison, on the bounded-second-moment branch one may keep the *whole* original J_a, including its high modeled children, while restricting the discrete side to bounded terminal height: D^*_{a,≤R}−LJ_a≥(c/2−o(1))S_U follows by subtracting only the true high tail in the previous proof. This observation does not require matching modeled-terminal clipping.
