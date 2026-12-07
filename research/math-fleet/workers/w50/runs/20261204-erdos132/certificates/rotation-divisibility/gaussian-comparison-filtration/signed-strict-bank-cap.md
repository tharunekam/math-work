# Strict signed-bank cap and the improved line obstruction

This argument supersedes the circle-count branch of signed-regular-diameter-fibers.md for the actual one-rare theorem. The regular-fiber description there remains a geometric conditional: the following strict inequality immediately forbids a good bank of size M. No circle-occupancy estimate is necessary.

Let F be the n-site set, s_i its nonempty signed F_p fiber populations, M=max_i s_i, t=n/p, and L its maximum occupancy of a real line. As established in signed-residue-population.md, the sole rare length is the diameter and its signed class is zero. For a nonzero step γ modulo sign, the unordered population M_γ of ALL its pairs equals Σ_i s_i s_(i+γ) (p odd, each such unordered pair appears exactly once). Its number k_γ of distinct true lengths therefore obeys

  (n+1) k_γ ≤ Σ_i s_i s_(i+γ) ≤ M Σ_i s_i = Mn.

In particular k_γ≤M−1 for every nonzero step. Fix an actual maximal fiber of M points. Every outsider sees at most M−1 lengths to those pins, and therefore lies on at least one of their binomial(M,2) perpendicular bisectors. Consequently

  n ≤ M + binomial(M,2) L .

This is a finite geometric covering, rather than a limit theorem. More precisely for every maximal anchor fiber at i, Σ_γ(s_(i+γ)+s_(i−γ))(M−k_γ) ≤ binomial(M,2)L, by counting all tied pairs in every row. The integer strictness k_γ<M is the essential observation.

There is a complementary bound for large M. Take k=ceil(2t). The total pair budget gives Σ_γ k_γ≤(n−2)/2, so fewer than p/2 nonzero *residue indices* belong to a bank with more than k colors. If M≥3k, select 3k pins in the maximal fiber. Each outsider from any of at least p/2−1 other residue indices sees these pins in at most k distance shells. The number of equally distant pin triples is at least k by discrete convexity: distributing 3k pins among k shells minimizes Σ binomial(s,3) at all shell populations equal to 3 (ties in the minimum are harmless). A triple of distinct points equidistant from an observer is noncollinear and has just one circumcenter. Thus there are at most binomial(3k,3)/k≤(9/2)k² such outsiders in total, and

  p ≤ 2+9 ceil(2t)²             if M≥3 ceil(2t).

If M<3 ceil(2t), the previous line covering gives n≤M²L. In the regime already proved for signed one-rare models we have t≥2, so k≤(5/2)t. Combining both cases gives, for instance,

  n ≤ 58 max{t²L,t³},     p ≤ max{sqrt(58 n L), 58^(1/3)n^(2/3)}.

In particular the established W50 positive-density-line theorem alone, L=o(n) under one rarity, proves n/p→∞ in any growing family of such signed models. If the quantitative input L≪_ε n^(43/52+ε) is used from the W50 parallel-line argument, one obtains p≪_ε n^(95/104+ε) after renaming ε. The displayed finite covering and cubic bounds use neither the line exponent nor any circle theorem.

The restriction is a necessary condition on the signed comparison model itself, in arbitrary positive characteristic p>2, and hence applies to the induced characteristic-p model at a ramified quadratic norm place. It is not a claim that all hypotheses generate any given prime model.
