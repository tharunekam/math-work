# Tight intervals for the natural normalized permanent

Let D_ij=|i−j|, S_ij=a_i a_j D_ij/n² its doubly stochastic scaling, and F₀=per(S)/(n!/nⁿ). The integer P=per D is the weight of the closed, empty transfer state after both endpoints at position n−1, as proved in path-distance-transfer.md. A single ordinary forward sweep to order N returns this state after every prefix n≤N, giving the entire list in O(N⁴) integer arithmetic operations. Restricting open slots to at most the number of remaining endpoints of the large order cannot remove a state which could complete at an earlier prefix.

Set w_i=â_i/a_i for the certified proposals â, R=(Σᵢⱼ â_i â_j D_ij)/n³, and Fhat=P(∏ â_i)²/(nⁿ n!). The probabilities Sᵢⱼ/n have uniform row and column marginals. Their weighted mean of uᵢⱼ=w_i w_j/R is one. The exact scale enclosures in natural-profile/natural-finite-scales.md and the checked rational value of R give |uᵢⱼ−1|≤h=1/200000. Jensen gives E log u≤0. Also log(1+t)≥t−t² for |t|≤1/2, as one sees by differentiation from t=0. Thus E log u≥−h². Using the marginals yields

    Rⁿ(1−nh²) ≤ (∏ w_i)² ≤ Rⁿ.

Indeed exp(−nh²)≥1−nh². Therefore Fhat/Rⁿ≤F₀≤Fhat/[Rⁿ(1−nh²)]. This reduces the sensitivity to the squared error of the scale proposal, even when all coordinates are allowed their full certified errors. Every intermediate value in the interval routine is rational. The proposal iteration is followed by an integer residual check per row and the two integer scale-box tests. Reported endpoints, in trillionths, are rounded out.

Run `node natural-normalized-prefix.js 21 169`. The independent one-deletion transfer agrees on all available P values; the receipt contains each full integer permanent. These are bounds for the natural reference at each of the listed dimensions.
