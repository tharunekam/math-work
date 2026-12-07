# A fixed fraction of affine moment collisions suffer macroscopic integer error

Let S₀⊂F_q be a set of s≥2 template roles, and let ρ_t∈{−1,1} for t∈S₀ with Σρ_t=0. For arbitrary real labels f on F_q define the affine discrepancy R_f(x,a)=Σ_tρ_t f(x+a t), with uniform x∈F_q and a∈F_q*. Put k=s−1 and δ₀=1/(16ks). If Pr(|R_f|>B)≤δ₀ for B≥0, more than q/2 of the values f(x), counted with multiplicity, lie in a single real interval of length at most 20s²B. This statement has no diameter or prior moment assumption on f.

For an integer B_h labeling (injective, all unordered h-term sums with multiplicity unique), every quantile B satisfying the preceding hypothesis obeys

    20h s² B + 1 ≥ (q/2)^h / h!.

For h-moment charts choose the squarefree balanced template s=2(h+1) from [the group theorem](UniformMomentFreimanGroup.md). At least a fixed h-dependent fraction of its affine copies, all giving exact equal (h+1)-sums on the original field chart, have integer error of order q^h. Choosing B strictly smaller than the displayed lower bound gives rejection probability strictly greater than δ₀. The B_h packing and the labels' being integers are needed only for this last step.

## From quantile control to uniform control on most slopes

Translate a positive role to zero; write V_a(x)=Σ_(u∈U)c_u f(x+a u) where c_u=±1, |U|=k, Σc_u=1. Let δ=Pr(|f−V_a|>B), c=q/(q−1), and η=2kcδ≤1/(4s). Independent uniform directions a,b at a prescribed x give

    Pr(|V_a(x)−V_b(x)|>2kB) ≤ η.

Indeed all 2k constraints centred at x+aU in direction b and x+bU in direction a have error at most B except with probability ≤η. Substitution into the two sums compares both central evaluations with the same double sum, to error at most kB each. For every x choose a value F(x) of one evaluation such that Pr_a(|F(x)−V_a(x)|≤2kB)≥1−η; such a value exists by averaging. If |f(x)−F(x)|>(2k+1)B, its test fails with probability at least 1−η, so at most δq/(1−η) labels fail this comparison.

Write δ_a for the fraction of errors >B at fixed a. At most 4kcδ(q−1)≤q/(4s) slopes have δ_a>1/(4kc). Fix any remaining a and x, let Z={x}∪(x+aU), and sample b. Each z∈Z has |F(z)−V_b(z)|≤2kB except with probability η. Each shifted test at x+b u in direction a fails with probability at most cδ_a. With positive probability all these comparisons hold since sη+kcδ_a≤1/2. Expanding once more yields

    |R_F(x,a)| ≤ [2ks+k]B

simultaneously as a deterministic bound for every x and every retained slope. This step removes the influence of arbitrary extreme labels on a small proportion of the original constraints.

## A surviving quadratic frame bounds the central half

Let g=F−mean(F). The full affine frame satisfies Σ_(x,a≠0)|R_F(x,a)|²=q s Σ_x g(x)²: the diagonal roles contribute s(q−1)Σg², and each off-diagonal ordered pair visits every ordered distinct pair of sites exactly once. Since Σρ=0, these contribute sΣg². Any single missing slope costs at most s²Σg² by Cauchy and translation invariance, so all retained slopes together contribute at least (3qs/4)Σg². Their uniform discrepancy bound yields

    Var(F) ≤ [4/(3s)] [k(2s+1)B]².

At least three quarters of the values F lie within twice that standard-deviation bound of their mean (if B=0 then F is constant). Apart from δq/(1−η) exceptions the corresponding f values are within (2k+1)B of F. The intersection has more than q/2 sites. The resulting interval radius is at most 10s²B for s≥2. If their integer labels form a B_h set then the h-sums of these central labels lie in an interval of length 20hs²B, which contains at most 20hs²B+1 integers. Counting their h-multisets gives the asserted lower bound.

## Uniform sampling over all balanced moment sums

The macroscopic-error conclusion also holds for a fixed positive fraction of all the ordered balanced pairs of (h+1)-multisets, sampled uniformly. In any fibre of the first h symmetric coefficients there are at most q split constants for a monic polynomial of degree ℓ=h+1. There are O_h(q^(ℓ−1)) multiset rows with a repeated root. Thus pairs with repeated roots on at least one side account for O_h(q^ℓ) ordered pairs; the identical squarefree pairs also contribute O_h(q^ℓ). The total balanced-pair count is at least binom(q,ℓ)²/q^h ≫_h q^(h+2). The remaining fraction 1−O_h(1/q) consists of disjoint squarefree ℓ-set pairs. For each such template its affine orbit gives the same discrepancy lower bound proved above, with s=2ℓ. Averaging the orbit bound, equivalently applying a fresh uniform affine map after sampling a uniform balanced pair, preserves the sampling law. For a threshold strictly below the integer lower cutoff the rejected proportion over all pairs is therefore at least δ₀(1−O_h(1/q)).
