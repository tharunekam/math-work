# Sharp first-order stability constants for the pentagon template

Consider a finite weighted graph G of total mass one, with a fixed assignment to the five cyclic sites of C₅. Give each unordered pair uv weight wᵤwᵥ. Write η for the total weight of actual edges violating this assignment (same or nonadjacent assigned sites). Suppose its minimum unordered edge energy on a physical half satisfies β(G)≥1/50−ε. Set δ=ε+η and suppose 0≤δ≤10⁻⁴. Then the given partition, whose class masses are Pᵢ, satisfies

    maxᵢ (1/5−Pᵢ) ≤ 40δ/3,
    maxᵢ (Pᵢ−1/5) ≤ (8/9)(10δ+8000δ²),
    missing allowed edge weight ≤ 10δ (1+200δ/3)/(1−200δ/3).

The total symmetric-difference weight from its complete pentagon blowup is at most the last bound plus η. This applies to every graph supplied with the indicated partition. The original graph may contain triangles.

For η=0, the best possible asymptotic upper coefficients as ε↓0 are, respectively, **40/3**, **80/9** and **10**. In particular 40/3 is sharp for the two-sided maximum class discrepancy and 10 is sharp for the weighted symmetric-difference distance even after optimizing over all five-partitions. One-sided mass sharpness is witnessed already by a weighted five-cycle. Edge-edit sharpness is witnessed by an explicit sequence of finite graphs from projective planes.

## Mass balance from ten genuine halves

Discard the edges counted by η and call the resulting graph H. Every physical half loses at most η, so β(H)≥1/50−δ. Let α be the independence mass in H. Razborov's triangle-free bound gives α≤2/5+20δ/3 exactly as in the earlier degree-free theorem. Indeed α≥1/2 supplies an independent half; when α=2/5+a≥2/5, with α≤1/2, the upper bound α(1/2−α)/2 is 1/50−3a/20−a²/2. The resulting inequality holds automatically also for α<2/5. [Razborov, Theorem 3.6](https://arxiv.org/abs/2104.09406)

Each Pᵢ+Pᵢ₊₂≤α. The two disjoint independent pairs covering the complement of i give 1−Pᵢ≤2α. The other three independent pairs sum to 1+Pᵢ≤3α. Consequently, if xᵢ=Pᵢ−1/5, then −40δ/3≤xᵢ≤20δ.

For any two distinct nonadjacent sites i,j, put r=1/2−Pᵢ−Pⱼ. There is a third site adjacent to j alone among these two. Take both i,j fully and a proportional mass r of that third class. This is always feasible: Pᵢ∈[0.198,0.202] and r∈[0.096,0.104]. Its H-energy is at most Pⱼr. Since it is at least 1/50−δ we obtain, for each of the ten oriented independent pairs,

    2xᵢ+xⱼ ≤ 10δ−10xⱼ(xᵢ+xⱼ) ≤ E,    E=10δ+8000δ².

Use the ordered pairs (0,2) and (0,3) with multipliers 1/3 each, then (1,4) and (4,1) with multipliers 1/9 each. Their left sides sum to x₀+(Σxᵢ)/3=x₀. The right sides sum to 8E/9. Rotation gives the upper mass estimate. On the stated interval, 8E/9≤40δ/3, so all |xᵢ|≤40δ/3.

## Missing allowed edges

Write Mᵢ for the missing weight between i and i+1 relative to the full class product. Use the particular half filling i,i+3 and adding rᵢ=1/2−Pᵢ−Pᵢ₊₃ from i+1. Its exact cost is Pᵢrᵢ−(rᵢ/Pᵢ₊₁)Mᵢ. Sum over the five choices. Cauchy–Schwarz gives

    ΣPᵢrᵢ = 1/2−(1/2)Σ(Pᵢ+Pᵢ₊₃)² ≤ 1/10,
    Σ(rᵢ/Pᵢ₊₁)Mᵢ ≤ 5δ.

Since rᵢ≥1/2−α≥1/10−20δ/3 and Pᵢ₊₁≤1/5+40δ/3, division gives the claimed edge estimate.

## Pentagons witnessing sharp imbalance

For 0≤t≤1/1000 consider the following two vectors on complete C₅. All entries are measured relative to the balanced vector (1/5,…,1/5).

| Deviations | Exact β on the whole interval | Sharp ratio at zero |
| --- | --- | --- |
| t(−4,1,1,1,1) | 1/50−3t/10−2t² | downward 4t/(1/50−β) → 40/3 |
| t(8,3,−7,−7,3) | 1/50−9t/10−18t² | upward 8t/(1/50−β) → 80/9 |

In the first row fill sites 1 and 3 and add from 0. In the second fill sites 1 and 4 and add from 2. Exact quadratic minimization over all half endpoints verifies the displayed formulas, using the standalone replay below. Every homomorphism C₅→C₅ is a cyclic permutation or reflection: the five signs ±1 on the edges must sum to zero modulo five, so they all agree. Thus relabeling cannot improve either discrepancy.

## Projective planes witnessing sharp edge distance

For each prime q let N=q²+q+1, and put d=(q+1)/N. Use five equal independent classes of N vertices of weight 1/(5N) each. Let H₀ be the complete balanced pentagon blowup. In each of its five bipartite class pairs delete the incidences of PG(2,q). Write B for the N-by-N point-line incidence matrix. Every point lies on q+1 lines, and two distinct points lie together on exactly one line. Thus BBᵀ=qI+J and B has every row and column sum q+1. The operator norm of B−dJ is √q, by restricting to the constant and constant-orthogonal spaces.

For a pair of arbitrary fractional selectors a,b∈[0,1]ᴺ, the error |aᵀ(B−dJ)b| is at most √q N. Every physical half of G is represented by five such selectors. Its energy differs from (1−d) times its H₀ energy by at most √q/(5N) after division by (5N)² and addition over the five edges. Conversely, a balanced optimal half of H₀ that takes a constant fraction across each class has precisely the energy (1−d)/50 in G. It follows that

    d/50 ≤ ε_q=1/50−β(G) ≤ d/50 + √q/(5N).

The edit from G to H₀ has weight d/5. Consider any other complete C₅ blowup K from an arbitrary partition of the original vertices, with A=E(H₀)∖E(K) and C=E(K)∖E(H₀). Write |S| for the unordered weighted pair mass. In each original consecutive class pair, A is a union of at most 25 disjoint rectangles obtained by the two new labels. The incidence estimate applies on each rectangle, hence the deleted weight inside A is at most d|A|+5√q/N. Therefore

    edit(G,K) ≥ d/5+(1−2d)|A|+|C|−10√q/N ≥ d/5−10√q/N.

Here d<1/2 for q≥2. Since √q/(Nd)=√q/(q+1)→0, the minimum distance to a complete pentagon divided by ε_q tends to 10. These examples have no forbidden edges in their original given class assignment. They are finite, triangle-free and C₅-homomorphic at every q.

The companion `verify-sharp-c5-template.py` verifies the class inequalities and exact endpoint intervals, and constructs the original finite incidence matrices for eight primes to check the integer Gram identities. Its finite checks supplement the displayed symbolic proof for arbitrary primes. The large-prime numerical lower bounds require only integer square-root upper bounds.

The exact full positive mass spectrum, pointwise sharp edge bound and joint variation estimate appear in `Exact-pentagon-stability-profiles.md`. The biregular characterization and its all-index extension are in `Odd-cycle-biregular-spectrum.md`.
