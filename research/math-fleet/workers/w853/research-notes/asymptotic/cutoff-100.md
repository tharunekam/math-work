# Every distance permutation at orders 100 through 109

For Dᵢⱼ=|i−j| and Aᵢⱼ=f(|i−j|) with f permuting 1,…,n−1 and f(0)=0, put q=Σ(f(d)−d)²/n². On each of these ten orders, log(per A/per D)≥q/256. The nonidentity case begins at q≥2/109²>.000010.

The natural-derivative argument is that of cutoff-110.md with four exact first-cofactor bounds. In the notation there, ‖R‖≤.006, 1ᵀΔH_d1≥−.44, ‖ΔH_d1‖₂≤.075 and ‖ΔH_d‖≤.36. Every lag record is read with the exact integer natural permanent and its signed bounds. The exact natural stochastic normalization lies in [1.191,1.19215]. The finite calibration uses tr(B₀⁴)≤.06527, while the odd trial permits residual .000037 and endpoint .421.

## A finite assignment bound on entry moments

Write aᵢ=n uᵢ(0), vᵢ=uᵢ(f)/uᵢ(0), and Kᵢⱼ=nSᵢⱼ=aᵢaⱼvᵢvⱼ f(|i−j|)/n. Fix a row i. For every distance d and image k, bound the sum of |1−Kᵢⱼ|^p over the one or two matching sites by an integer C_dk in thousandths. The inputs use certified multiplicative enclosures of the natural scales. Enclose each scale product on the 1/1024 grid and use both endpoints of the permitted scale interval. The convex absolute power attains its interval maximum at an endpoint. Include the exact diagonal contribution 1. Reject |k−d|>√(n²q_max), with the search radius rounded outwards.

For any nonnegative λ and any integer prices ψ_k, the row sum of the costs at the distinct assigned columns is at most

    λ n² q_max + Σ_d (ψ_d + max_k [C_dk − λ(k−d)² − ψ_k]).

The code uses a common integer scale for the prices and penalties and recomputes the entire right side after the assignment algorithm proposes prices. Its final rational bound is valid for every proposed price. Average the rowwise bounds to obtain a global absolute moment. This strengthens the scalar diagram bounds through the top of the direct interval. A second instance with scale factors fixed at one certifies the raw second moments at q≤.350 and q≤.480. The original assignment bound is sufficient below .180.

## Scaling and operator bounds

For row i, put c_d=Σ_{j:|i−j|=d} âⱼ, where â denotes the certified trial scales. Bound each sign of Σ_d c_d(f(d)−d) by sorting signed c_d+λd and adding λ n²q_max/2. This identity uses Σ d(f(d)−d)=−n²q/2. The difference from the true scale sum costs at most 2m·10⁻⁶√(n·n²q_max). Multiplying by aᵢ/n² bounds both sides of the raw row mass. At the largest shell q≤.455 the uniform row-mass interval is [.988924,1.114625]. These enclosures remain valid on the entire straight segment in the distances. The separate continuation for the scaling target keeps the signed raw matrix perturbation bound constant throughout its own interpolation.

The signed and Fourier-absolute operators satisfy their respective Schur bounds from tensor-band-schur.md. The checker uses the outward squared constants 25.550 and 25.587 multiplied by q/n and the fourth power of the largest scale ratio, when applicable. These improve only the operator bounds. Frobenius bounds retain the independent 2A₄ majorant. At parameters where the profile overlap estimate is negative, the continuation uses its positive analytic overlap from the scale floor.

The direct high-degree tail uses the finite centered-ESP constants from centered-esp-by-degree-21-169.json. The verifier requires every squared factor to be ≤1.751 and requires ≤1.383 on degrees 7 through n−7. The coefficient bounds rely on the full-amplitude angular projection and the proved low-degree centered identities. At the start of the direct tail all used degrees are above six. In the complex-circle small-displacement argument only the whole-degree 1.751 bound is needed.

The exact small check covers [.000010,.025] in 326 cells, with worst logarithmic slack .0168129. The 247 direct cells cover [.025,.126], with smallest lower 1.192693 against 1.19215. The fifteen mixed-capacity shelves cover [.126,.455] and supply the needed gain floors below .126. The universal minimum-scale argument covers q≥.455. Run `node cutoff-100.js natural-profile/profile.json` from the asymptotic notes directory. Its costs, scalar inequalities and signed lag inequalities are rechecked at their original units.
