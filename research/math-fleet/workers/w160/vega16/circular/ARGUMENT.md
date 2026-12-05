# A finite weighted circle argument for the Andrásfai support folds

The published finite-graph theorem is due to Bedenknecht, Mota, Reiher and Schacht, *On the local density problem for graphs of given odd-girth*, Theorem 1.2 and Proposition 3.1. The argument here specializes their forward-interval estimate to weighted classes and uses a minimum cyclic prefix sum to choose the interval. It requires neither a rational approximation of weights nor a blow-up construction.

Let d ≥ 2, n = 3d − 1, and index the classes modulo n. In the Andrásfai graph F_d the neighbors of i are i+d through i+2d−1. Suppose the nonnegative weights w_i have total one and each block of d consecutive classes has mass at most 2/5. These blocks are independent; the condition therefore follows from the strict independent-set bound in the Vega problem. Write Q for the ordered edge-energy form.

Define f_i = w_i/2 + w_{i+1} + … + w_{i+d−1}, and write t_i = w_i(f_i−3/10). The forward and backward nonneighbor sums have the same weighted average. Counting self-products with coefficient one half gives

    2 Σ_i w_i f_i = 1 − Q(w).

Every neighborhood is a d-class block, so its mass is at most 2/5. Hence Q(w) ≤ 2/5 and Σ_i t_i ≥ 0.

Choose a class a just after a minimum prefix sum of the cyclic charge sequence. Every consecutive block starting at a has nonnegative charge. For a block that crosses the end of the list, its sum equals a difference of prefix sums plus the nonnegative total charge.

Starting at a, take whole classes until reaching mass one half, using the required amount of the last class b. A block of d classes weighs at most 2/5, so b−a ≥ d in the unwrapped order. The complement of the first 2d classes has d−1 classes and weight at most 2/5. Consequently b−a ≤ 2d−1. Let U=[a,b−d], let u be its mass, and let P_i be the mass from a up to but excluding i. All classes from a to b−1 are fully selected.

The unordered energy E of this half is the sum over i in U of the weight w_i times the selected mass from i+d to b. These are precisely the induced edges because the interval has span at most 2d−1. Thus

    E = Σ_{i∈U} w_i (1/2 − P_i − w_i/2 − f_i)
      = u/2 − u²/2 − Σ_{i∈U} w_i f_i
      = 1/50 − (u−1/5)²/2 − Σ_{i∈U} t_i.

The second equality uses Σ w_i(P_i + w_i/2) = u²/2, obtained by expanding the square. The final charge sum is nonnegative by the choice of a. Therefore E ≤ 1/50 and the ordered energy is at most 1/25. The selection already has at most one partially filled class.

The support search identified eight maps onto F₄ certifying 112 Vega16 support patterns outside the earlier Wagner, nine-vertex, and ten-vertex support tables. The search into F₅ added no patterns. The source proof above covers the mathematical F₄ bound; deriving the canonical Vega16 statement on those patterns additionally requires a checked Lean realization of the argument and the support lift. The unrestricted heavy-core statement remains open.

Source: https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf
