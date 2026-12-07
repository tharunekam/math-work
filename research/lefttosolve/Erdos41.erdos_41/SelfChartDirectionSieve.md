# How many coordinate systems can fit the prefixes of an ordinary B₃ row?

Fix a price D and a prime q. Let X be any ordinary B₃ chart in F_q³, chosen before its high-coordinate direction. The chart can have very unequal fibres in some directions. Let its physical readout, radix and bounded number of exceptional lines be as in PhysicalChartEndpointMoment.md. For a projective covector l, allow an arbitrary nonzero scalar multiple, both remaining coordinates of the frame, all translations and reflections and all choices of exceptional lines. Also allow the ordinary integer B₃ row itself to be chosen after seeing this frame. Require its count up to H to be at least c H^(1/3) throughout H₀≤H≤q³, where c>0 and H₀ are fixed. A row of bounded cubic price supplies this lower bound.

Write B for the number of exceptional native positive gaps of that row on [0,q³], in the sense of PhysicalChartEndpointMoment.md. For small δ>0, the fraction of projective high-coordinate directions permitting any such choices with B≤δq² is at most

    O_c,C,r(1/q + δ^(3/2)).

For B≤C₀q^(4/3) the fraction is actually O_(c,C,r,C₀)(q^(-4/3)). Both statements are uniform over the abstract chart. They are estimates over all adapted rows satisfying the finite count assumption. They require neither a random query row nor a moment restriction on the input chart.

## A sixth moment divided among the directions

Put n=|X|. Distinct unordered triple sums give n≤(6q³)^(1/3). For a direction l let m_z count its parallel plane fibres, let S_k be the sum of its k largest fibres, and let F(ξ)=∑_(x in X) exp(2πi ξ·x/q). Finite orthogonality and the B₃ property give

    ∑_(ξ≠0) |F(ξ)|⁶ = q³(6n³−9n²+4n)−n⁶ ≪ q⁶.
    V_l := ∑_(s≠0) |F(sl)|² = q ∑_z m_z²−n².

The lines l partition all nonzero frequencies. Power means give ∑_(s≠0)|F(sl)|⁶≥V_l³/(q−1)². Independently, for an arbitrary chart the fraction with q⁻¹∑m_z^(3/2)>M is O(M^(-6)) for sufficiently large M. Indeed Cauchy–Schwarz yields (∑m_z^(3/2))²≤n∑m_z². These bounds are invariant under the chosen representative of l.

For the finer exceptional-gap estimate, first use the ordinary physical interval bound in PhysicalChartEndpointMoment.md, which holds in the frame now under test. Test the single height H=floor(t q²) with t=ceil(C₁(1+δ^(3/2)q)); choose C₁ large depending on c,C,r and take δ small. For sufficiently large q this height belongs to [H₀,q³]. The error 1+q^(1/3)+√B is at most half the required main count after absorbing the interval-bound constants. Hence S_k≳q^(2/3)t^(1/3), with k≤C₂t. In particular

    ∑ m_z² ≥ S_k²/k ≳ q^(4/3)t^(-1/3).

By decreasing the upper threshold on δ if necessary, q times this estimate dominates 2n². Every such direction spends ≳q⁵/t from the disjoint sixth-moment budget. There are at most O(qt) such projective directions, out of q²+q+1. Enlarging the constant extends the probability estimate through larger δ as a vacuous bound. If B≤C₀q^(4/3) the same single height with a fixed large t gives one plane containing T≥c' q^(2/3) sites.

## Sharper count of rich ordinary planes in prime fields

For any B₃ chart in F_q³, an affine line contains O(q^(1/3)) points, since its distinct triple sums take at most q values. Count all affine planes with at least T=c' q^(2/3) chart points, including parallel ones. If there are at least n such planes, take n of them. Rudnev's point–plane incidence theorem gives O(n^(3/2)+n q^(1/3)) incidences, from the maximum collinearity of chart points. This is less than nT for large q, since n=O(q). Thus the total number m of rich planes is less than n. For any projective pencil of these planes, the chart points outside the common projective line occur in at most one member. Each contains at least T−O(q^(1/3)) such points, including when the line is at infinity. Thus the number k in a pencil is O(n/T).

Apply Rudnev's theorem in the opposite direction. For n≥m the incidence upper bound is O(n√m+nk), so m T≪n√m+n²/T gives m≪(n/T)²≪q^(2/3). Both applications satisfy the theorem's characteristic bound because the smaller side is at most n=O(q). The proof uses M. Rudnev, *On the number of incidences between points and planes in three dimensions*, Combinatorica 38 (2018), arXiv:1407.0426, Theorem 1 and duality. This derives the claimed O(q^(-4/3)) fraction. More angular information may be available when the low-coordinate line and the high-coordinate plane must form one particular flag.

For any predetermined sequence of distinct increasing primes, take marginally uniform projective directions, with arbitrary dependence across primes. Even if the abstract charts vary deterministically (or are conditioned upon and the directions retain uniform marginals), the sharp probability is summable. Almost surely only finitely many stages permit any query row with the stated cubic lower counts and B≤C₀q^(4/3). For the weaker conclusion B=o(q²) at every sufficiently large stage, the first probability tends to zero at any predetermined vanishing tolerance. Even without a predetermined rate, for fixed δ the liminf event is bounded by O(δ^(3/2)); take δ↓0. Thus almost surely no single cubic-priced row can meet that all-stage tolerance. Taking the countable union over rational c>0 and integer H₀ extends this statement to arbitrary positive lower cubic counts. The choice and amount of contamination are part of these quantifiers.

## The canonical self-derived chart and its distinguished direction

For ANY true ordinary row, let b=floor((q−1)/3). Take its sites x<b³, and let X be their three exact base-b digits in F_q³. Each coordinate of an integer triple sum is less than q before digit carries; therefore any field equality implies equality of the original integer sums. This makes X an honest modular B₃ chart with no thinning. Its converse for general charts requires a physical radix large enough to suppress ordinary carries. This auxiliary radix is distinct from the 3q≤b≤Cq readout used above.

For this self-chart, positive cubic lower counts at all ranks force ∑m_z^(3/2)≳_c q log q directly: the first k high-digit bins contain ≳c(b² k)^(1/3) sites for 1≤k<b (with endpoints rounded down). Apply the dyadic Hardy estimate from PhysicalChartEndpointMoment.md, or Hölder on differences of dyadic partial sums. The coordinate of its top digit is selected by the construction and so can be one of the few exceptional directions. It also contains ≳_c q^(2/3) sites in the coordinate plane z=0 and ≳_c q^(1/3) on the nested line y=z=0. None of these three facts gives the same physical bound after a generic linear change of the abstract field coordinates. In particular the probabilities above cannot be used to erase the actual self-chart of an unknown true row.

The accompanying native check uses a known true 20-site row, q=61 and b=20. The field sums of all 1,540 unordered triples are distinct. Among all 3,783 projective covectors exactly one has a plane with eight or more sites; its largest plane has nine. The check directly counts each projected triple convolution and verifies every per-line energy inequality and the global sixth-moment identity by integer arithmetic. Reproduce with node checks/verify_self_chart_directions.js. The general incidence and endpoint arguments here are paper proofs.
