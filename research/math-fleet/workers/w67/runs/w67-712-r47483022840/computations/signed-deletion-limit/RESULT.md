# The limiting signed deletion ceiling and its finite-support correction

Let B₁₇=379 and Bₙ₊₁=⌊(n+1)Bₙ/(n−2)⌋. On n distinct positions the signed count F of ordinary triples minus nonfork holes is at most Bₙ. Write Uₙ=Bₙ/choose(n,3). The limit L of these upper bounds satisfies

    Uₙ − 3/[n(n−1)] ≤ L ≤ Uₙ.

To see this, set d=n−2 and (d+3)Bₙ=dBₙ₊₁+r with 0≤r<d. The upper quotients Uₙ are nonincreasing by exact binomial scaling. For the lower quotient [2Bₙ−(n−2)]/[2 choose(n,3)], its change has the sign of d[2Bₙ₊₁−d−1]−(d+3)[2Bₙ−d]=2(d−r)>0. The endpoints differ by 3/[n(n−1)], which tends to zero. At n=65,536 the exact interval is [3702139338967/6701478379520, 115691854489/209421199360], of width below 0.0000000007. This identifies the ceiling produced by integer deletion; the optimum signed template density may be smaller.

For an admissible template with k positive-weight colours and arbitrary real probabilities p, let W(p) be its expected three-draw signed score. Then

    W(p) ≤ L − 1/(1250k).

For an integer blowup of total size M, let F be the signed count on distinct triples, and J=Σaᵢaⱼ over directed arcs. The exact repeated-colour identity gives M³W=6F−3M²+9J+2M. Antisymmetry gives 2J≤M²−M. From the interval above, 6F≤L M(M−1)(M−2)+3(M−2) when M≥17. Hence

    W ≤ L − (3L−3/2)/M + (2L+1/2)/M² − 6/M³.

For real probabilities take M=100k. Reserve ⌊Mpᵢ⌋ positions of each colour, filling the remaining r<k positions independently from the residual probability vector. Coupling samples with replacement to fresh draws on repeated random positions gives an additive error at most 6r/M²; this is the three-pair union bound with signed scores in [−1,1]. The n=256 endpoint comparison gives 0.5524<L<0.553, so 3L−3/2>0.1572 and 2L+1/2<1.606. Now 0.1572M−1.606−6k≥8k. Dividing by M² proves the claim. In particular the same strict support correction can be subtracted from each rational Uₙ for n≥17.

The bound concerns signed scores. The ordinary tetrahedron-free density and the general registered theorem remain open.
