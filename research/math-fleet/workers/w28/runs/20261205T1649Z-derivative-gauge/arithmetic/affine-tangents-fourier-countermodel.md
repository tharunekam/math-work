# A Fourier-decaying singular model with all affine subsequential slopes and no positive finite derivative

The ordinary totient CDF admits positive affine subsequential tangents at a dense Gδ set of centres and has an almost-linear lower interval-mass bound. Those facts can coexist with failure of every finite positive derivative, even with nearly square-root Fourier decay. The following dyadic construction shows the obstruction to deducing the prize assertion from these analytic properties alone. It makes no assertion about the derivative of the actual Euler CDF.

For each integer M≥1 there exists a continuous strictly increasing singular distribution F on [0,1], with measure ν, enjoying all of the following properties.

* Every small interval J⊂[0,1] has ν(J)≳_M |J|/(log(1/|J|))^(1/M).
* On a dense Gδ set of interior centres x, for every d>0 some sequence h→0 satisfies (F(x+uh)−F(x))/h→du, locally uniformly in u.
* The ordinary derivative is nowhere finite and strictly positive in the interior.
* The Fourier transform satisfies |ν̂(t)|≪_M,ν (1+|t|)^(−1/2)(log(2+|t|))^B for a finite B. In particular this example has Hausdorff dimension one as a measure, and does not reproduce the zero Hausdorff dimension of the Euler law.

## Splits and ordinary derivatives

At dyadic levels nⱼ=2^(Mj), j≥1, split each parent mass into 1/4 and 3/4, in an orientation to be fixed later. At all other levels use half in each child. Normalized mass below means cell mass divided by cell length. Descending across a special level multiplies that density by 1/2 or 3/2. The largest depth-n mass is at most 2^(−n) n^a for a=(log₂(3/2))/M, and the smallest is at least 2^(−n)n^(−1/M), up to constants at the smallest depths. This gives a nonatomic, full-support measure; every small interval contains a dyadic subinterval of comparable length. These facts yield the first property.

Given the first n−1 bits under Lebesgue measure, the event of taking the heavier child at a special level has probability 1/2. These events at successive special levels are independent by their constant conditional probabilities. Under ν the same conditional probabilities are 3/4. Thus their empirical frequencies tend almost surely to 1/2 and 3/4 respectively by the strong law, proving singularity for every fixed orientation. If F'(x)=L∈(0,∞), the normalized masses of all dyadic intervals containing x with length tending to zero converge to L: write the difference of endpoint increments from x and bound the total endpoint errors by o(length). This includes dyadic x, using one binary realization and closed intervals, which have the same mass as their half-open versions. The child/parent ratio of these normalized masses would converge to one, contradicting the jumps at the special levels.

## Simultaneous slopes

Fix an open interval O in (0,1) and choose a dyadic seed cell compactly inside it. Let its density be b>0. After r higher and s lower choices at special levels, any path making those choices reaches density b(3/2)^r(1/2)^s. The nonnegative integer pairs (r,s) can make this quantity arbitrarily close to any prescribed d>0, with r+s arbitrarily large. Indeed log₂(3/2) is irrational by unique prime factorization. Choose arbitrarily large integers r so that r log₂(3/2)−log₂(d/b) is arbitrarily close to an integer s, necessarily nonnegative eventually. The local orientations do not prevent this choice of path. The cell I reached just after its final chosen special level therefore has the desired density b' and can be at arbitrarily large special level nⱼ.

The next nⱼ₊₁−nⱼ−1 levels are fair. Descendants at depth nⱼ₊₁−1 inside I have the same density b', so for all y,z∈I with y≤z,

    |F(z)−F(y)−b'(z−y)| ≤ 2 b' 2^(−nⱼ₊₁+1).

Only the two boundary fine cells contribute to the error. Choose a midpoint x of I and an intermediate h=2^(−floor((nⱼ+nⱼ₊₁)/2)). For any fixed T and arbitrarily late choices the whole x+[−T,T]h stays in I, h is arbitrarily small, and the displayed error is o(h). Choose b' sufficiently close to d. The strict condition sup_{|u|≤T}|(F(x+hu)−F(x))/h−du|<ε persists on an open set of centres by uniform continuity. For fixed rational d>0 and integer T,N the union over 0<h<1/N of the strict conditions with error 1/N is thus open dense in (0,1), requiring the testing window inside (0,1). Intersect over the countable choices. For any real d>0 a diagonal sequence of rational slopes and increasing T,N gives the stated locally uniform affine subsequential tangent.

## Orientations with Fourier decay

Choose the orientations by independent fair signs σ_I, one on each special parent. Let νₙ be the measure uniform within each n-cell of its prescribed mass; ν₀ is Lebesgue measure on [0,1]. These measures converge weakly to ν. Only special levels contribute to the telescoping Fourier increments. Write N=2^(n−1), let m_k be the parent masses at a special level n, indexed by 0≤k<N, and put θ=t/N. Integrating the density difference on the two halves of each parent expresses the increment as

    ν̂ₙ(t)−ν̂ₙ₋₁(t) = G(θ) S(θ),   S(θ)=Σ_{k<N} σ_k m_k exp(−2πikθ),

where G(θ) is the Fourier transform of (1/2)(1_[0,1/2)−1_[1/2,1)) on [0,1], up to orientation convention. Its zero mean and its two constant pieces yield |G(θ)|≪min(|θ|,1/|θ|) away from zero with G(0)=0.

Condition on all earlier orientations. Then Σm_k²≤max m_k≪2^(−n)n^a. For each fixed θ, Hoeffding's inequality on real and imaginary parts gives P(|S(θ)|>u)≤4 exp(−c u²/Σm_k²). On a uniform grid of N² points in the circle, take u=A 2^(−n/2)n^((a+1)/2), with A large depending only on M. The union-bound probability is summable in n. Moreover |S'|≤2πNΣm_k=2πN so the grid controls all θ at extra cost O(1/N). Borel–Cantelli gives, with probability one, a finite orientation-dependent constant bounding the global supremum of |S| by C 2^(−n/2)n^B at all special levels, with B=(a+1)/2. The finitely many exceptions enlarge C only.

Take 2^k≤|t|<2^(k+1). For n≤k the increments sum absolutely to O(|t|^(−1) Σ_{n≤k}2^(n/2)n^B). For n>k they are O(|t| Σ_{n>k}2^(−3n/2)n^B) in total. Both are O(|t|^(−1/2)(1+k)^B). The transform of ν₀ is O((1+|t|)^(−1)). This proves the final property and permits fixing one set of orientations. The Hausdorff dimension statement alternatively follows directly from m_I≤2^(−n)n^a and a dyadic cover without invoking Fourier dimension.

## Precedent and scope

Continuous strictly increasing singular functions with some finite nonzero derivatives are known, even on a dense set of Hausdorff dimension one. See J. Fernández Sánchez, P. Viader, J. Paradís and M. Díaz Carrillo, Nonlinear Analysis 75 (2012), 5010–5014, https://doi.org/10.1016/j.na.2012.04.015, and J. Math. Anal. Appl. 434 (2016), 713–728, https://doi.org/10.1016/j.jmaa.2015.09.036. The present construction addresses a different implication: favourable affine tangent subsequences, uniform lower interval masses and quantitative Fourier decay can all occur while ordinary positive finite derivatives are absent. The actual prime law additionally has its particular factor arithmetic, mutual dependence of adjacent scales after observing a hit, and zero-dimensional concentration.