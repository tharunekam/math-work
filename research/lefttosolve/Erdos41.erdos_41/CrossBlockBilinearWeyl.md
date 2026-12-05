# Strong bilinear and multiaffine Weyl cancellation on actual integer B₃ blocks

Let e(t)=exp(2πit), and let ‖t‖ be distance to the nearest integer. An integer B₃ set means unordered triple sums, with repetitions, have unique representations. Let B⊂[0,M], C⊂[0,N] be two finite integer B₃ sets, M≤N, of sizes m,n>0. They can be disjoint blocks of the same sequence or different sets. For real α define

    Q_α(N)=min{q≥1: ‖qα‖≤2/N}.

There is an absolute constant C₀ such that for **all** complex weights |u_b|,|v_c|≤1,

    |∑_(b∈B,c∈C) u_b v_c e(αbc)|/(mn)
       ≤ C₀ [ N (1+(M/Q_α(N))^(1/3)) / (m n³) ]^(1/6).

Intervals may be translated independently: translating coordinates changes only the two endpoint phases and a common scalar. The bound therefore uses interval diameters. In particular, if m≥ηM^(1/3) and n≥ηN^(1/3), its right side is at most C_η (M^(−1/3)+Q_α(N)^(−1/3))^(1/6). For irrational α this tends to zero as M→∞, uniformly over all N≥M and all such blocks and weights. For badly approximable α, ‖qα‖≥c/q, the bound is O_(η,c)(M^(−1/18)). The small block may grow arbitrarily slowly compared to the large block.

## Exact integer concentration on a short Bohr arc

For any α,θ consider the points b∈B with ‖αb−θ‖≤1/N. Partition [0,M] into sixteen intervals of diameter ≤M/16 (with the last endpoint included). In one interval choose a base point b_0 and integers k_b so |αb−θ−k_b|≤1/N; for small N the asserted estimate follows by enlarging an absolute constant, so we may take N≥4. For any two differences d_i=b_i−b_0, l_i=k_(b_i)−k_(b_0) we have

    |d₁l₂−d₂l₁| ≤ |d₁||l₂−αd₂|+|d₂||l₁−αd₁| ≤ 4M/(16N)<1.

The determinant is an integer and hence zero. If there are two or more points, all difference vectors are multiples of one primitive vector (q,p) with q>0. From any nonzero vector obtain |qα−p|≤2/N, so q≥Q_α(N). In particular all b are in **one integer arithmetic progression of step q** within that cell. If the progression has index span L, its B₃ subset of k points satisfies k(k+1)(k+2)/6≤3L+1 simply by counting the integer triple sums. Thus the maximal occupancy K of any arc of radius 1/N among the αb satisfies

    K ≤ C (1+(M/Q_α(N))^(1/3)).

For irrational α, Q_α(N)→∞ because every fixed nonzero denominator has positive distance from an integer. No Diophantine rate is assumed. This concentration estimate handles long near-rational stretches and arbitrary chosen positive-density B₃ subblocks.

## Sixth moment and a local large-sieve estimate

Put S(t)=∑_(c∈C)v_c e(ct). Grouping unordered triples gives ∫_0^1 |S(t)|⁶dt≤6n³: each integer triple sum has at most six ordered representatives and the sum of all ordered multiplicities is n³.

For completeness take H=ceil(3N)+1 and let F_H(t)=H^(−1)|∑_(j=0)^(H−1)e(jt)|² be the Fejér kernel. V=2F_(2H)−F_H has Fourier coefficient one for every |k|≤H, L¹ norm ≤3, and |V(t)|≤C H(1+H‖t‖)^(−2). Thus P=S³=P*V and |P(t)|²≤3(|P|²*|V|)(t) by Cauchy–Schwarz. For every t, ∑_(b∈B)|V(αb−t)|≤C N K: partition both sides of t into successive arcs of length 1/H and sum the inverse-square decay with occupancy at most K per arc. Consequently

    ∑_(b∈B)|S(αb)|⁶ ≤ C N K n³.

Hölder bounds the weighted bilinear sum by m^(5/6) times this quantity to the power 1/6. Substituting the exact short-arc estimate proves the theorem.

## Consequences for original integer correlations

For each fixed irrational α and arbitrary real β and γ, the normalized signed average of e(α(b−c)²+β b+γ c) on B×C tends to zero under the same conditions: absorb αb²+βb and αc²+γc into the arbitrary weights and use the theorem with coefficient −2α. By the Weyl criterion the fractional parts of α(b−c)² are uniformly distributed. This includes **true cross-block differences** of a hypothetical positive-liminf B₃ sequence, without taking a tangent, subsequence, rational convergent, or a model in a finite group. For a counterexample, prefixes have the required lower occupancy, and disjoint terminal portions obtained by removing o(N^(1/3)) earlier vertices do as well. More generally any pair of selected windows satisfying the explicit size bounds is permitted. Joint equidistribution for finitely many phases follows when every nonzero integer combination of their leading coefficients is irrational. These conclusions also hold after independently thinning the blocks by fixed positive proportions, or testing against arbitrary bounded endpoint labels.

The unrestricted density assumption on the sequence only supplies the needed occupancies. A general infinite set can have all its pair differences avoid a quadratic recurrence condition by growing sufficiently irregularly; the quantitative B₃ sixth moment and arithmetic progression packing rule out that behavior here.

## Higher-order mixed phases

Fix k≥2 and a real irrational α. Let B_i⊂[0,M_i] be arbitrary integer B₃ blocks with |B_i|≥η M_i^(1/3), min M_i→∞. For any real multiaffine polynomial

    F(x₁,…,x_k)=α x₁···x_k + ∑_(S proper subset of {1,…,k}) c_S ∏_(i∈S) x_i,

the average of e(F) on the block product tends to zero, uniformly in every lower coefficient c_S and all bounded individual vertex weights. A multiaffine polynomial has degree at most one in each variable. Hence for the top mixed term alone, all torus characters with nonzero integer frequency tend to zero. For example, for a degree-k ordinary polynomial with irrational leading coefficient, its k successive finite differences along k separately sampled block vertices produce the uniformly distributed phase k! α x₁···x_k.

Here is a uniform induction proof. Relabel the blocks so M_k is largest and take M=M_(k−1) for the second-largest. On fixing the remaining k−2 variables, the last two coordinates have bilinear coefficient t, where t is itself multiaffine in the fixed variables with leading coefficient α. All the other conditional terms are separable endpoint phases. For any fixed integer T≥1 the final bilinear average has magnitude ≤C_η(M^(−1/3)+T^(−1/3))^(1/6) unless Q_t(M_k)≤T.

The exceptional choices lie in ⋃_(1≤j≤T){‖jt‖≤2/M_k}. If k=3, t=αx+c and the short-arc lemma with coefficient jα, shifted center −jc and window M_k shows this exceptional proportion tends to zero uniformly in c. If k≥4, use the induction statement with k−2 variables and each fixed integer multiple of the irrational leading coefficient. The distribution of t modulo one is then asymptotically Haar, uniformly in its lower coefficients. More explicitly, majorize a fixed small neighborhood of the finitely many rational points of denominators ≤T by a continuous periodic function with arbitrarily small integral; approximate it uniformly by a trigonometric polynomial and use induction on each nonconstant Fourier character. Let the widths of those fixed neighborhoods tend to zero. The true arcs 2/M_k are eventually contained in them. This proves exceptional proportion o_T(1). First let all block lengths grow and then let T→∞. The base k=2 is the quantitative theorem proved above. Bounded weights on fixed variables can be discarded in the exceptional proportion estimate.

The companion validator checks the underlying exact collinearity and triple-count assertions across 1,729 short arcs on ten integer lifts of finite Bose sets through field size 31, including 1,092 non-singleton cells. The proof here is a mathematical argument, not yet a kernel formalization of the large-sieve estimate. Uniform Weyl cancellation excludes specific structured ways to avoid cross-block additive patterns; it does not by itself force an exact repeated integer triple or close the unrestricted Erdős 41 theorem.
