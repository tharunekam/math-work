# A quantitative lower bound for the worst fixed power prefix

For 0<δ<1 write W(δ)=liminf as x→∞ of min_b pinnedY(⌊x^δ⌋,x,b)/x. The interval has fixed left endpoint one. Set c=exp(−γ). The estimates of RobustCompletion.md, with their preliminary uniform sieve made quantitative, imply

    liminf_{δ↓0} log W(δ)/log(1/δ) ≥ exp(−c) = 0.570376001675…

In detail, for each 0<λ<1/(exp(c)−1), and all sufficiently small positive δ,

    W(δ) ≫_λ (log(1/δ)/δ)^{λ/(1+λ)}.

All constants in the eventual x-threshold may depend on δ. This is an iterated lower bound for arbitrarily prescribed initial residues. It neither supplies a fixed-rate estimate when δ varies with x nor determines the unrestricted Y. It is a written analytic deduction; the finite translation identities are separately isolated for Lean.

## Tracking the sieve level

Given a large fixed C, use α=C^(−1/λ) and β=1/2 in RobustCompletion.md. Its strict integrated-capacity margin holds for all C sufficiently large depending on λ. The continuum construction supplies an assignment with unused color budget at least 1−β. Its patterns use at most

    m = max(2,D(⌈C/α⌉+2)) ≪ C^{1+1/λ}/log C

sites, by the classical upper sieve on globally admissible sets. Only finite types occur for each fixed C. For a preassigned prefix through v=x^δ, the uniform relative error needed in each vertex-incidence main term is η=c₀/(1+C), for a sufficiently small absolute c₀. This point matters: an error reciprocal to the *number* of patterns could destroy the bound. Fix smooth nonnegative type weights at each C, losing at most 1/16 from the objective, then approximate the weights on each role by upper and lower step functions. These fixed meshes may have arbitrarily many cells depending on C. Their approximation sums differ in the continuum degrees and objective by a prescribed small absolute error, by uniform continuity and the finite number of roles. A relative incidence error η multiplies the sum of nonnegative main terms, bounded by 1 at each vertex. The total benefit is ≤cC, so trimming the weighted degrees and rounding the thinned hypergraph cost O(η(1+C))+o_x(1) in normalized benefit. The old stock estimate likewise has error O(η C)+o_x(1); choose c₀ to leave positive slack. No uniform rate in x is needed for the finite-mesh limits, Kahn's theorem, or the probability of atypical degrees.

Here is a fixed-absolute-constant sieve level that gives this η simultaneously. Separate all primes through P₀=⌈2C/α+20⌉ by exact CRT. Their product Q₀ and all CRT class counts are constants while x→∞. Every remaining local density for starts or anchored prime labels has the form g(p)=d/p or (d−1)/(p−1) with 1≤d≤m: no two distinct offsets coincide beyond P₀. Thus g(p)≤1/2. Partition P₀<p≤v into bands

    v^{2^{−j−1}} < p ≤ v^{2^{−j}}  (j=0,1,…),

truncating the last band at P₀. By the ordinary prime harmonic estimate on [w,w²], uniformly every band has Σ g(p)≤A m and product V_j=∏(1−g(p))≥exp(−2A m), for an absolute A. There are O(loglog x) bands.

On each band use the adjacent even upper and odd lower Bonferroni truncations U_j, L_j, with top even order k_j the least even integer above A₁(m+log(1/η)+j+1), for a sufficiently large absolute A₁. For the independent local main terms, the relative gap is at most

    exp(2Am) (eAm/(k_j+1))^{k_j+1} ≤ η·2^{−j−4}.

This also follows if the band contains fewer primes, when the truncations are exact. Take the ordinary vector upper bound ∏U_j and lower bound ∏U_j−Σ_j(U_j−L_j)∏_{i≠j}U_i. The latter is valid pointwise: each true indicator lies between the lower and nonnegative upper weight, and the difference of products telescopes. Their relative main-term errors are O(η). Every modulus appearing is squarefree, with

    log e ≤ log Q₀ + Σ (k_j+1)2^{−j} log v
          ≤ log Q₀ + A₂(m+log(1/η)+1) log v .

Each expansion coefficient has magnitude ≤1+#bands because the prime bands determine its unique factorization into band subvectors. Choose δ≤1/[8A₂(m+log(1/η)+1)] so for all sufficiently large x every modulus is ≤x^{1/4}. For integer starts the aggregate CRT error is ≤O(loglog x) times a fixed-C constant times Σ_{e≤x^1/4}m^ω(e)=o(x/log^m x). For anchored prime labels, the corresponding weighted progression error at level x^1/4 is O_C(x/log^A x) for arbitrarily large fixed A by the Cauchy–Schwarz/Bombieri–Vinogradov calculation in RobustCompletion.md. The initial primes ≤P₀ produce only a fixed multiplicity. Changing a random row after v still has bounded effect and their squared effects sum to O_C(x²/v), so all necessary error probabilities vanish even after the fixed-C polynomial unions. The singleton stock case d=1 is included. This proves that δ up to an absolute constant divided by m+log(1/η)+1 is sufficient.

Combining this estimate with the given m bound proves completion through Cx for every assignment up to x^δ whenever

    δ ≤ c_λ (log C)/C^{1+1/λ}

and C is sufficiently large depending on λ. Solving for C and then taking λ up to (exp(c)−1)^{-1} gives the two claims above. The same formula would replace exp(−c) by exp(−c/g) if one assumes D(B)~gB/log B, while retaining the classical upper bound in the complexity estimate.

## Finite objects and prior data

The separate source TranslatedTemplate.lean gives the exact equality between the number of integer shifts realizing a fixed slot h and the number of template points strictly above h. It gives a simultaneous boundary-loss bound for a maximizing template and the admissibility of any translated, thinned selection. Its registered kernel status must be checked from the gate, separately from the analytic theorem.

All 125 independently enumerated D(B), 4≤B≤128, agree with the previously published minimal-length list [OEIS A020497](https://oeis.org/A020497); the 79 entries directly available for this range in the text of [A023193](https://oeis.org/A023193) also agree. The two immutable OEIS Git blobs used are 9017d0f16e32567e011c538725bb98867fbdaed4 and e3252d96b1238e9dacd9674f7df214884bbd1926, respectively. These optimal cardinalities are prior data. The finite comparison additionally checks the translation and thinning counts of the proposed construction.

For the inputs and their scopes see RobustCompletion.md, MultiPatternLimit.md, [Hensley–Richards, *Primes in intervals*](https://matwbn.icm.edu.pl/ksiazki/aa/aa25/aa2548.pdf), [Ford's sieve notes](https://ford126.web.illinois.edu/sieve2023.pdf), and [Kahn's edge-coloring theorem](https://doi.org/10.1006/jcta.1996.0001).
