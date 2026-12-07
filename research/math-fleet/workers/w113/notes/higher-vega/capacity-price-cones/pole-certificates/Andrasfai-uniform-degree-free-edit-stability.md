# Uniform linear stability of sparse halves in every Andrásfai homomorphism class

Let G be a finite simple graph with nonnegative vertex weights w summing to one. A physical half is a vector 0≤y≤w with sum 1/2. Write β(G,w) for the minimum of its unordered energy Σ_{uv∈E(G)} yᵤyᵥ. Delete zero-weight vertices when discussing homomorphisms. Write F_d for the cyclic graph on 3d−1 vertices with edge differences d through 2d−1.

**Theorem.** Suppose the positive support of G maps to some F_d. For 0≤ε≤10⁻⁶, if β(G,w)≥1/50−ε then the following conclusions hold uniformly in d and the number of vertices.

1. Removing vertices of total mass at most 700ε leaves an induced subgraph with a homomorphism to C₅.
2. Its five classes, measured in the original probability measure, each have mass within 720ε of 1/5. The total weight of its missing edges across consecutive classes is at most 440ε.
3. There is a partition of the original graph into five classes whose masses are within 1420ε of 1/5. The unordered weighted symmetric difference from the complete pentagon blowup of this partition is at most 1140ε. Each edited pair uv is counted with mass wᵤwᵥ.

There is no degree condition on any vertex of G. The edit estimate includes edges of a complete target blowup that were absent from the original source. The two-sided conclusion supplies a linear modulus for the degree-free equality theorem in the companion note.

## Extracting a pentagon target

Push w onto the target F_d and use all target edges. A target half lifts proportionally on each occupied fibre. Its energy in the source is at most its target energy. Thus the target's own β is at least 1/50−ε. Let α be its maximum independent-set mass, ρ its ordered weighted edge density, and Dᵢ the weighted degree of target position i. Every neighborhood is independent, hence Dᵢ≤α and ρ≤α.

Two inequalities used below are β≤ρ²/8 on a weighted F_d and β≤α(1/2−α)/2 whenever 2/5≤α≤1/2. The cyclic interval proof of the first and the real-weight formulation of the second are given in `Andrasfai-all-indices-degree-free-equality.md` at a22c49a4cb988b1143a8a7609efc45225e2f02d1. The second is Razborov's Theorem 3.6, applied via weighted blowups and a limit. [Razborov, *More about sparse halves in triangle-free graphs*](https://arxiv.org/abs/2104.09406)

It follows that ρ≥2/5−(1001/100)ε. Indeed the proposed lower bound is positive and its square is at most 4/25−8ε on the stated interval. If α>1/2 there is an independent half, contradicting the hypothesis. For α=2/5+t with t≥0 the independence bound is 1/50−3t/20−t²/2. We obtain

    α ≤ 2/5 + a,    a = 20ε/3,
    Σᵢ wᵢ (α−Dᵢ) = α−ρ ≤ (20/3+1001/100)ε.

Remove target positions of degree Dᵢ≤751/2000. Their total mass m satisfies

    m(α−751/2000) ≤ α−ρ,
    α ≥ ρ ≥ 2/5−(1001/100)10⁻⁶.

These give m≤700ε. On the remaining positive target positions, the normalized induced weighted degree of every position is strictly greater than (751/2000−m)/(1−m)>3/8. The final strict inequality holds throughout m≤7/10000.

The remaining induced target graph maps to F_d. Choose the least e into whose F_e it maps. Every image position is occupied, since an omitted site of F_e folds to F_{e−1} for e≥2. The explicit folding contracts unit gaps beginning at 0,e−1,2e−1 when the omitted site is 0, as proved in the companion note. The normalized image degree of each position is at least the degree of any one preimage. Summing its 3e−1 row degrees counts every position's mass exactly e times. Therefore e>(3e−1)3/8, forcing e<3. Both F₁=K₂ and F₂=C₅ map to C₅. This constructs the five classes at the level of the full remaining target graph. Pull them back to the original graph.

## Stability on five classes

Let Pᵢ be the unnormalized masses of the five high classes, with indices modulo five and consecutive indices adjacent. Put s=ΣPᵢ=1−m. For every i the classes i and i+2 were independent even in the original target F_d restricted to those sites. Consequently Pᵢ+Pᵢ₊₂≤α. The four classes other than i are partitioned into two such independent pairs, giving s−Pᵢ≤2α. The three remaining pair sums add to s+Pᵢ and give s+Pᵢ≤3α. Thus

    1/5−m−2a ≤ Pᵢ ≤ 1/5+m+3a.

In particular |Pᵢ−1/5|≤720ε. For each i write rᵢ=1/2−Pᵢ−Pᵢ₊₃. The bounds on P imply 49/100≤rᵢ/Pᵢ₊₁≤1. A genuine half in G takes all of i and i+3, the fraction rᵢ/Pᵢ₊₁ of the weight of each vertex in i+1, and zero elsewhere. Only actual edges between i and i+1 contribute. Let Mᵢ be their unordered missing weight relative to PᵢPᵢ₊₁. Since the energy of each of these five halves is at least β,

    Σᵢ (rᵢ/Pᵢ₊₁) Mᵢ ≤ Σᵢ Pᵢrᵢ − 1/10 + 5ε.

The correlations cancel after summing. Explicitly,

    Σᵢ Pᵢrᵢ = s/2 − (1/2)Σᵢ(Pᵢ+Pᵢ₊₃)²
              ≤ s/2−2s²/5
              = 1/10+3m/10−2m²/5.

The inequality is Cauchy–Schwarz applied to five pair sums with total 2s. We obtain ΣMᵢ≤(100/49)(5+210)ε<440ε. A C₅ homomorphism forbids all other high-to-high edges. Assign all originally removed vertices to any classes. The total weight of unordered pairs incident to them is at most m, so the new partition has weighted symmetric difference at most 1140ε and class-weight error at most 1420ε. At ε=0 the same proof gives the complete balanced pentagon on the positive support.

The accompanying `verify-andrasfai-degree-free-stability.py` recomputes the constants using fractions. It verifies the five-class quadratic identity by coefficient recovery on all basis vectors and pair sums, and checks the five pair-sum identities as exact linear forms.
