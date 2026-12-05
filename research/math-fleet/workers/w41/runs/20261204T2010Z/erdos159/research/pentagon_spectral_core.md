# Pentagon cores with a two-sided spectral gap

Let H be a finite simple four-cycle-free graph with m edges, P pentagons, and maximum degree Δ. Count an unoriented pentagon once. Write Λ for the maximum number of pentagons through an edge. Opposite vertices are distinct and are indexed by pairs of neighbors of the endpoints, so Λ≤(Δ−1)². An initial pentagon is required below, and the integer L≥1 satisfies L≤P/(4m). Put B=ceil(log₂(2m)) and φ=P/(8ΛmB).

There is a connected edge subgraph F, and an induced graph J=H[V(F)], with all the following properties.

* Every F-edge has at least L pentagons entirely in F.
* F has conductance at least φ. Its pentagon density P(F)/|E(F)| is at least P/(2m), hence its order is at least 5P/(2m).
* Its minimum degree δ is at least 1+L/(Δ−1).
* Writing S_X for the normalized adjacency of a connected graph X, its upper and lower spectral gaps satisfy

      1−λ₂(S_F) ≥ φ²/2,      1+λ_min(S_F) ≥ (2−2cos(π/5)) L/(2Λ).

  Both bounds transfer to J after multiplication by δ/Δ. The independence bound applies to the induced J.

## Alternating edge deletion and cut removal

Work with any nonempty component of the current edge graph, discarding isolates. Delete an edge on fewer than L surviving pentagons whenever there is one. If a component has a proper cut of size less than φ times its smaller side volume, delete that cut. Continue until neither operation is possible. Volumes are sums of degrees in the current component before deleting the cut.

Weak-edge deletions destroy fewer than Lm pentagons. To count the cut deletions, charge the smaller side's volume to its participating vertices at their current degrees. After such a charge the component containing the vertex has at most half the former volume. Degrees and component volumes can only decrease under either operation. Consequently any vertex is charged at most B times, at most its initial degree each time. At most 2φmB cut edges are deleted. Each destroys at most Λ pentagons, leaving at least P−Lm−2φΛmB≥P/2. The terminal components use at most m edges in total, so some F has P(F)/|E(F)|≥P/(2m). Averaging loads in F gives an edge with 5P(F)/|E(F)| distinct opposite vertices. Every remaining edge xy also satisfies L≤(d_F(x)−1)(d_F(y)−1), proving the minimum-degree claim.

If S is independent in F, every original H-edge inside S was deleted as a weak edge. A split cut could not have separated two vertices in the same final component. Restricting that deletion order to any nonempty edge subgraph of H[S] exhibits an edge with fewer than L pentagons in that subgraph. This retains the earlier independence estimate for F from the edge-core criterion in internally-supported-pentagon-edges.md.

## Rayleigh quotient estimates

On a single pentagon C, for any real f,

    Σ_{xy∈C}(f(x)+f(y))² ≥ c₅ Σ_{x∈C}f(x)²,   c₅=2−2cos(π/5)>1/3.

The five Fourier modes on the cycle give the eigenvalues 2+2cos(2πj/5) of its signless Laplacian, which proves the display. Sum over surviving pentagons in F. An edge is counted at most Λ times and a vertex at least Ld_F(x)/2 times. Dividing by Σd_F(x)f(x)² proves the lower spectral-gap bound. More precisely, weighting each surviving edge by its exact pentagon load gives a random walk with 1+λ_min≥c₅/2 uniformly. Its weighted degrees are twice the number of cycles at each vertex.

For completeness, let g≥0 have support of volume at most half that of F. Integrating the conductance inequality over the level sets of g² gives Σ_edges |g(x)²−g(y)²|≥φΣd_F g². By Cauchy–Schwarz the left side is at most the square root of 2(Σd_F g²)(Σ_edges(g(x)−g(y))²). Split an arbitrary f into its positive and negative deviations about a weighted median. Each part meets the support restriction, their energies sum to at most the energy of f, and the sum of their squared masses is at least the minimum over translations. This proves 1−λ₂(S_F)≥φ²/2.

Restoring edges on V(F) increases both ordinary and signless edge energies. Since d_J(x)≤(Δ/δ)d_F(x), their respective denominators increase by at most Δ/δ; for the ordinary Laplacian minimize the translated weighted mass over all constants. Both gap transfers follow.

## Quantitative consequence

Use the earlier induced trimming of a C₄-free ambient graph G of order n and independence a. When n exceeds a sufficiently large absolute multiple of a^(3/2), the trimmed H has order ≥n/4, minimum degree ≥n/(5a) and Δ≤3√n. Its pentagon density satisfies P/m≥c(n/a)³/a from the sphere argument. Put b=a²/n, and consider large a with b≥1. Choosing L=floor(P/(4m)) gives

    |V(J)| ≥ c a²/b³,       δ/Δ ≥ c/b²,
    absolute spectral gap of S_J ≥ c/(b⁶ log²(2+a)).

Here P/(mΛ)≥c/b² and B=O(log(2+a)). For sufficiently large absolute trimming constants P/m is large enough that the floor costs at most a factor two. The last bound combines the two separate Rayleigh inequalities. In particular, any failure of a fixed power saving has induced examples J of order a^(2−o(1)) and absolute normalized spectral gap a^(−o(1)). Their spanning edge-rich graphs F also have two-sided gap a^(−o(1)). This is stronger than an edge count or a trace lower bound and prevents appending a bipartite tail from destroying the lower spectral gap of the induced witness.

One conditional power saving follows. If every sufficiently large connected induced subgraph J in a hereditary C₄-free class has absolute normalized spectral gap at most |V(J)|^(−σ) for a fixed σ>0, the preceding displays imply

    n ≤ Cσ max{a^(3/2), a^(2−2σ/(6+3σ)) log(2+a)^(2/(6+3σ))}.

Indeed c/(b⁶ log²(2+a))≤C b^(3σ)/a^(2σ). When b<1 the quadratic logarithmic bound recalled in logarithmic-pentagon-hierarchy.md handles bounded a, and ensures b≥1 for large a. When |V(J)| is below the fixed size threshold or the trimming condition fails, n=O(a^(3/2)) after adjusting constants. This spectral hypothesis is not established for the unrestricted graphs.

For the adjustable high-chromatic version take a hypothetical near-quadratic sequence n=a²/b, where b→∞ and b=a^o(1), and fix r>0. Choose L=floor(a²/b^(3(r+3))), still below P/(4m). An F-independent S then obeys the earlier inequality |S|≤a[3+max(2√a,(10aL)^(1/3))]≤C a²/b^(r+3). Since |F|≥c a²/b³, its chromatic number is at least c' b^r. Both gaps remain a^(−o(1)). Thus the high chromatic number, strong internal support and two-sided expansion can all be required in the same surviving component, with α(J)≤a. No unrestricted bound follows from this argument alone.

## Exact finite replay

Run `node pentagon_spectral_check.js` to reproduce `pentagon_spectral_results.json`. Four fixtures give twenty exact positive-definiteness certificates using fraction-free integer elimination. The small graphs also have exact conductance by full cut enumeration. One fixture restores an unsupported edge of its induced graph. A 270-vertex C₄-free fixture joins two 133-vertex polarity graphs by a pentagon and adds a leaf. With L=5 and the stated cut budget, two cut edges destroy one pentagon; four weak edges are then removed. The 32,208 remaining pentagons lie in two components of order 133. Their diameter-two conductance certificates validate termination without enumerating exponentially many cuts. These finite calculations are checks of the construction and inequalities; the asymptotic conclusions above follow from the hand argument.
