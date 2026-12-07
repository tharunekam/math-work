# Degree-free sparse-half stability on the cut closure of Andrásfai-homomorphic graphs

Let W:[0,1]²→[0,1] be a symmetric graphon. A half is a measurable 0≤f≤1 with ∫f=1/2, of unordered energy (1/2)∫W(x,y)f(x)f(y) dx dy. Denote the infimum by β(W). Suppose W is a cut-metric limit of finite weighted graphs, each of which admits a homomorphism from its positive support to some Andrásfai graph F_d; the indices may vary without bound.

**Theorem.** β(W)≤1/50. For 0≤ε≤10⁻⁶ with β(W)≥1/50−ε, there is a measurable set of mass at most 700ε whose removal leaves a graphon with a C₅ homomorphism almost everywhere. The five surviving class masses differ from 1/5 by at most 720ε in the original measure. Their missing unordered edge mass between consecutive classes is at most 440ε. A partition of the whole probability space has class masses within 1420ε of 1/5, and its complete pentagon graphon U satisfies (1/2)∫|W−U|≤1140ε. In particular, β(W)=1/50 holds exactly for complete balanced pentagon graphons, up to null sets and measure-preserving equivalence.

This includes graphons with a measurable circular coordinate φ:[0,1]→ℝ/ℤ such that almost every pair with W(x,y)>0 has circular distance between φ(x),φ(y) strictly greater than 1/3. Neither the cut-closure theorem nor the circular corollary requires a degree bound.

## Compactness of the six labels

Use a common atomless probability space and measure-preserving representatives with W_n→W in cut norm. A finite weighted graph is represented by intervals of its vertex weights; integrating a fractional half on each interval recovers exactly its physical vertex capacities. For each f with 0≤f≤1, layer cake gives |∫(W_n−W)f(x)f(y)|≤||W_n−W||_cut. Thus |β(W_n)−β(W)|≤||W_n−W||_cut/2. The known finite upper bound passes to the limit.

Let ε_n=1/50−β(W_n), so ε_n→ε_*:=1/50−β(W)≤ε. The finite theorem at bae7f290209d6a9baaaf70d9e04e66eadecd8708 removes mass m_n≤700ε_n and gives five high classes. At the endpoint ε=10⁻⁶ one may use the same finite proof on the slightly enlarged interval ε_n≤101/100000000. For clarity, at that upper bound the following inequalities retain strict room: 700(2/5−(1001/100)ε_n−751/2000)>1001/100+20/3, and (751/2000−700ε_n)/(1−700ε_n)>3/8. The density square and the half-fraction minimum also remain valid there, as checked in the companion script.

Write f_{n,0},…,f_{n,4},r_n for the indicator functions of the high classes and the removed class. Passing to a common subsequence, all six converge weak-* in L∞ to functions f₀,…,f₄,r. This is sequential weak-* compactness on [0,1], whose L¹ is separable. They are nonnegative and sum to one almost everywhere. The six masses converge to P₀,…,P₄,m. In particular m≤700ε. The finite mass estimates also give |Pᵢ−1/5|≤720ε.

For every pair (i,j) of equal or nonconsecutive high labels, the integral ∫W_n f_{n,i}(x)f_{n,j}(y)=0. Replacing W_n by W changes this by o(1). The integral operator with kernel W is compact on L² because W is bounded and hence Hilbert–Schmidt. Weak-* convergence of the indicators implies weak L² convergence. Its image under that integral operator converges strongly in L²; pairing with the other weakly convergent indicator gives

    ∫ W(x,y) fᵢ(x) fⱼ(y) dx dy = 0.

By nonnegativity W vanishes almost everywhere on {fᵢ>0}×{fⱼ>0}. Only finitely many label pairs are involved.

## Preserving masses while choosing a measurable class

Partition the probability space by the exact positive-label support among f₀,…,f₄,r. There are at most 63 nonempty support patterns. In each such domain S, the six nonnegative numbers ∫_S fᵢ and ∫_S r sum to its measure; labels absent from the pattern receive zero. Atomlessness partitions S into measurable pieces of exactly those six sizes. Assign each piece to the specified label. Every assigned point is in the positive support of its label up to null sets. The resulting measurable partition has the six specified masses and still has W=0 on every forbidden high pair.

The finite approximants give Pᵢ+Pᵢ₊₂≤2/5+(20/3)ε by the target independence estimate in the earlier theorem. Equivalently one may use the already transferred pointwise class deviations for the next calculation. On the resulting high classes apply the five genuine physical half probes from that theorem. Put rᵢ=1/2−Pᵢ−Pᵢ₊₃, so 49/100≤rᵢ/Pᵢ₊₁≤1, and let Mᵢ=∫_{Cᵢ×Cᵢ₊₁}(1−W), an unordered consecutive-pair missing mass. Filling i and i+3 and taking the constant fraction rᵢ/Pᵢ₊₁ of i+1 has energy Pᵢ rᵢ−(rᵢ/Pᵢ₊₁)Mᵢ. Thus

    (49/100) ΣMᵢ ≤ 5ε+3m/10 ≤ 215ε.

Here the quadratic identity ΣPᵢrᵢ≤(1−m)/2−2(1−m)²/5 is the same one as on finite classes. This proves the 440ε estimate. Assign the removed class arbitrarily to the five labels. All its affected unordered pairs have mass at most m, yielding the stated global edit and class bounds. For ε=0 the result is exactly complete balanced C₅; conversely its known minimum is 1/50. For graphons, fractional halves can also be approximated in energy by indicators of mass 1/2: condition on increasingly fine finite partitions approximating W in L¹, and select in each atom the mass of the fractional half. This gives the same infimum for measurable sets.

## An explicit cut-distance perturbation bound

On the same probability space let V be any graphon with ||V−W||_cut≤τ, where W belongs to the above closure. Then β(V)≤1/50+τ/2. If β(V)≥1/50−ε and ε+τ/2≤10⁻⁶, the proof gives a genuine partition for V whose complete pentagon U satisfies

    (1/2)∫|V−U| ≤ 1140(ε+τ/2)+5τ,
    maxᵢ |mass(Cᵢ)−1/5| ≤ 1420(ε+τ/2).

Indeed β(W)≥1/50−ε−τ/2. Take its already obtained full partition. On each of the five rows Cᵢ, the neighboring labels form one measurable union and the nonneighboring labels form its complement. The change of the disagreement integral from W to V on the first rectangle is the negative of the signed integral of V−W; on the second it is its positive signed integral. Each rectangle has absolute change at most τ, giving 5τ in unordered normalization. No regularity in the degrees or edge values of V enters. The same bounds for the infimum over partitions follow for cut distance, by taking common measure-preserving representatives with any arbitrarily small extra cut error.

## The circular corollary

Set N=3d−1 and assign x to the integer part of Nφ(x), taking representatives in [0,1). Retain W(x,y) only if the two assigned sites are adjacent in F_d. A pair of circle coordinates of distance strictly greater than 1/3 has a fixed positive margin; both rounded cyclic distances are eventually at least d in numerator units. Thus the retained W_d converges to W in L¹ by dominated convergence. Each W_d admits a measurable homomorphism to a finite F_d. Its step conditional expectations on refining finite partitions respecting those fibres converge in L¹, and still vanish on all forbidden fibre pairs. Such finite step graphons are themselves cut limits of finite F_d-homomorphic simple weighted graphs. One elementary construction splits each step into equal-weight atoms and independently retains each allowed cross pair with its prescribed step probability. The expected cut kernel is the desired step kernel apart from the vanishing diagonals, and a bounded-summand concentration inequality followed by a union bound over the two test subsets gives cut error tending to zero. Alternatively the full quantitative proof for W_d works directly: push its fibre masses to F_d, carry out the finite target pruning, and use its own measurable half probes to count missing edges. Either construction gives the circular assertion.

The distance convention here permits arbitrary zero-weight or zero-kernel pairs. Pairs at exactly 1/3 that carry positive kernel mass need a separate argument; the margin used for rounding is explicit.
