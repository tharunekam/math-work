# A finite Sidon extension with lists of consecutive lifts

Let `F` be a finite Sidon subset of the integers in `[0,S]`, where Sidon means that an unordered sum, allowing a doubled summand, determines its summands. Let `B` be a Sidon subset of the cyclic group of order `M`, with `M > 2S`. Write `D` for the positive differences in `F`.

Suppose an existing set of odd indices `T₀` represents distinct residues of `B`, and `2F ∪ (2T₀+1)` is Sidon. For other residues `b ∈ B`, prescribe a list of distinct nonnegative integers congruent to `b` modulo `M`. Require every listed integer to exceed `S` and, if `T₀` is nonempty, to exceed `max(T₀)+S`. When the prefix is nonempty, also require every listed integer `t` to satisfy `t+t₀+1 ∉ F+F` for each `t₀ ∈ T₀`. A sufficient numerical condition is `t > 2S−min(T₀)−1`. Empty lists are permitted. The simpler empty-prefix case only needs the bound `S`.

## Quantitative extension

Make a simple graph on the unused residues under consideration. Join `b` and `c` when `b−c ≡ δ (mod M)` for some `δ ∈ D ∪ (−D)`. Write `E` for its number of edges and `d_b` for its degrees. Each positive difference `h ∈ D` names at most one ordered pair of residues in `B`, by modular Sidon uniqueness. Thus `E ≤ |D| = binom(|F|,2)`.

If all lists contain at least `L ≥ 1` choices, there is a simultaneous assignment of one listed lift to every unused residue except at most

    floor(E / (2L−1)).

Adjoining these odd marks, in the form `2t+1`, preserves the Sidon property. The lists can use consecutive periods, with each residue starting at its own location. In particular, `|F|` choices per residue suffice to retain every residue when `F` is nonempty. Indeed, `E ≤ binom(|F|,2)` implies that every induced subgraph has a vertex of degree at most `|F|−1`. Use the reverse of a successive low-degree deletion order and the list assignment below.

## Proof

For an edge ordered as `(b,c)`, the signed difference `δ` in its defining congruence is unique, since all candidates lie in `[−S,S]` and `M > 2S`. After a lift for one endpoint is chosen, at most one lift for the other realizes that signed difference. Nonadjacent residues have no forbidden difference.

Order the vertices uniformly at random. Retain a vertex if it has fewer than `L` earlier neighbors. In the inherited order assign its lift while avoiding each retained earlier neighbor's single forbidden integer. At most `L−1` choices are forbidden. For a vertex of degree `d`, the number of its earlier neighbors is uniform on `0,…,d`. Its omission probability is zero if `d<L` and `(d+1−L)/(d+1)` otherwise. In the second case

    (d+1−L)/(d+1) ≤ d/(4L−2)

because `(d−(2L−2))(d−(2L−1)) ≥ 0` for every integer `d`. Sum over vertices using the degree sum `2E`. Some order omits at most the floor of the resulting expectation. The constant is optimal for this abstract graph estimate: for disjoint copies of the complete graph on `2L` vertices, with identical lists and each edge forbidding equal choices, exactly `L` must be omitted in each copy. This sharpness statement concerns the abstract list problem.

The combined odd indices are Sidon because their residues in `B` are distinct and `B` is modular Sidon. Two mixed even–odd sums can coincide only when an odd-index difference equals an `F` difference. New–new conflicts were excluded by the assignment, old–new conflicts by separation, and old–old conflicts by the prefix hypothesis. An even–even sum and an odd–odd sum involving a new index cannot coincide: any putative equality has form `f+f′ = t+t′+1`. If `t′` is new, both new indices exceed `S`, so the right side exceeds `2S`. If `t′` is old, the stated list condition directly rules out the equality. All sums involving only old marks were already valid.

## Simultaneous quotas

Different vertices may have different list lengths `L_b`. The same proof retains vertex `b` with probability `min(1,L_b/(d_b+1))`. To force at least `q_j` selected residues from each of finitely many sets `V_j`, require `0 ≤ q_j ≤ |V_j|` and

    sum over j of [ sum over b in V_j of max(0,1−L_b/(d_b+1)) ] / (|V_j|−q_j+1) < 1.

An order which meets all the quotas exists by Markov’s inequality and a union bound. Alternatively minimize the conditional expectation of the same weighted loss when fixing each successive vertex. Once a prefix of the order has been fixed, an unordered vertex with `k` earlier neighbors and `r` still-unordered neighbors has retention probability `min(r+1,max(0,L_b−k))/(r+1)`. All these quantities are finite rational numbers.

For the rank cutoff `C_k = D₀(k+1)4^k`, assign each candidate residue a deadline and only put lifts with `2t+1` at or below that deadline in its list. In a quota for `C_k`, count the residues whose deadlines are at most `C_k`; then subtract the already present marks at or below `C_k` from the required `2^k+1`. This gives an explicit sufficient test on a single set of lists for hitting all specified cutoffs. The bound gives no fixed positive integer `D₀` for which the test succeeds at every horizon.

## Extending an original prefix without moving its marks

Let an arbitrary finite Sidon set `F ⊂ [0,S]` have `m ≥ 1` marks. Choose an integer window `[U,U+W−1]` of length `W`, with `U > max(2S,S+W)`. The sums in `F+F`, `F+T`, and `T+T` then lie in pairwise disjoint intervals for every `T` in this window. The mixed sums are distinct as soon as `Δ⁺T` and `Δ⁺F` are disjoint. Consequently the same bounded-lists proof works for the direct union `F ∪ T` whenever `M > 2S` and all new lifts are chosen in that window. It preserves every individual old mark and rank cap.

There is also an unconditional estimate requiring no relation between a modular period and the span of the prefix. Choose any ordinary Sidon set `B` of `q` points in this window and join two points when their positive difference occurs in `F`. The graph has at most `binom(m,2)` edges because each difference has at most one representation in `B`. Take a random vertex ordering and retain the vertices with no earlier neighbor. They form an independent set, and Cauchy–Schwarz bounds its expected size below by

    sum over b of 1/(d_b+1) ≥ q²/(q+2E) ≥ q²/(q+m(m−1)).

Thus some compatible extension has at least the ceiling of the displayed lower bound. Unlike deleting one vertex for every conflict, this remains positive when `m²` exceeds `q`.

For an explicit uniform bound, choose the largest power of two `q ≤ sqrt(W)` when `W ≥ 4`. There is a cyclic Sidon set of cardinality `q` modulo `q²−1`: take the discrete logarithms of `θ+t` over `t ∈ 𝔽_q`, for a primitive `θ ∈ 𝔽_(q²)`. Equality of two products gives equality of both coefficients in the basis `1,θ` after cancelling `θ²`, and hence equality of the two unordered pairs. Choose the standard representatives and translate them into the window. Since `sqrt(W)/2 < q ≤ sqrt(W)`, the fixed-prefix extension bound is at least

    min(sqrt(W)/4, W/(8m²)).

Indeed, for positive `a,b`, `a²/(a+b) ≥ min(a/2, a²/(2b))`, and we may take `a=q, b=m²`. At width of order `m² log m`, this ensures order `log m` compatible new marks uniformly in the old prefix. It does not guarantee the order `m` new marks needed to sustain a fixed critical coefficient. This calculation strengthens the elementary single-block deletion estimate in W69's LOCALIZED-BLOCKS.md in the intermediate-width regime. No priority in the mathematical literature is claimed.
