# Joint matching laws on arbitrary fixed trees of four-label constraints

Worker w34, Erdős 241. This extends RESEARCH_INDIVIDUAL_FOUR_LABEL_FIBERS.md to different shifts on edges sharing actual labels. The hypotheses and normalizations of that note apply. The argument gives a necessary joint law at scalar saturation. It leaves the coefficient-one interval theorem open.

## The finite patterns and their continuum law

Start from a root vertex and add k≥1 edges successively. Each edge uses one existing vertex and three new vertices. In every edge designate two positive and two negative roles. For an integer shift vector t=(t_e), count all labelings v↦a_v in A satisfying

    Σ_(positive v in e) a_v − Σ_(negative v in e) a_v = t_e

on every edge. Reuse of a numeric label at different vertices is allowed. Multiply each labeling by a product of fixed continuous spatial test functions over its 3k+1 vertices, and call the sum R_F(t).

There is a continuous, compactly supported joint density ρ_F of these same k linear forms of independent μ-labels with the given product weights. If m³/N→λ>0 and Fourier separation holds, then

    (1/N^k) Σ_(t∈ℤ^k) | (N^k/m^(3k+1)) R_F(t) − ρ_F(t/N) |² → 0.     (1)

At scalar saturation let c=∫g² and λ=2/c, with g the pair-sum density. There are windows m²≪T≪N such that, outside o(T^k) shift vectors in [1,T]^k, each individual unweighted fiber has (2^k+o(1))m labelings. Uniform sampling from these fibers and rescaling every marked vertex gives weak convergence to the following probability distribution. Draw the root with law μ. Given a parent label, sample its three children by the conditional distribution of the other three coordinates of the single-edge law in RESEARCH_INDIVIDUAL_FOUR_LABEL_FIBERS.md, given the coordinate in that parent's designated role. Repeat independently at the different edges after conditioning on the labels already drawn. This includes any fixed number of distinct mesoscopic shifts at a common label. A diagonal choice of T and exceptional sets works for any countable collection of fixed trees and tests, with a separate exceptional set in each dimension. This does not assert independence of children within one edge.

## Why the Fourier estimate survives all tree sizes

For a vertex v its Fourier argument is ℓ_v(θ)=Σ_(e incident to v) sign(e,v) θ_e. The Fourier transform of the lattice pattern counts is the product of the one-vertex transforms at those arguments. For ANY designated vertex r, reroot the incidence tree there. At each edge arbitrarily give its three children the three distinct colors 1,2,3. For each color the k arguments at vertices of that color form a unimodular basis of the k Fourier variables. Indeed, list edges with parents before descendants. The vertex selected from edge e has incident variable ±θ_e plus only variables of strictly later child edges. This is a triangular integer change of variables with diagonal ±1. It preserves Haar measure on the torus. In particular some vertex argument has N||ℓ_v(θ)||≥R/C whenever some coordinate has N||θ_e||≥R, with a constant depending only on the fixed finite pattern. This follows by inverting just one such integer basis and using the triangle inequality for distance to integers.

On this outer region remove the two squared copies of a vertex factor with large argument, bounding them by m² times the squared minor-arc supremum for its fixed weight. Sum over the finitely many choices of this vertex. Reroot there and apply Hölder with exponent three to the three color classes of the remaining 3k squared factors. For each class the unimodular change makes its integral of the product of sixth powers factorize into k one-dimensional integrals. B₃ bounds each by a constant times m³. Thus, after Fourier variables are rescaled by N and the count transforms normalized by m^(3k+1), the L² outer mass is at most a tree- and weight-dependent constant times (N/m³)^k times the squared minor-arc supremum for the normalized transforms. Its iterated limit is zero. Principal compact convergence follows directly by weak spatial convergence.

## Continuity of the continuum density, including on coincident shifts

Write h for the signed triple-sum density. Signed uniqueness gives h≤2/λ Lebesgue-a.e. This follows by the elementary B₃ signed fiber count: away from the m original labels the number of ordered representations is at most two, and the degenerate contribution on the original labels is O(m²)=o(m³). For bounded child functions b,c₁,c₂ define the parent expression in a positive role by

    L_t(b,c₁,c₂)(a) = ∫ b(x) g_(c₁,c₂)(a+x−t) dμ(x),

where g_(c₁,c₂) is the density of the weighted sum of two independent μ-labels. A negative parent uses −t and the corresponding exchanged roles. The density is L² since its modulus is dominated by ||c₁||∞ ||c₂||∞ g. For every fixed t the formula gives an L¹(μ) function independent of the representative of the density: the law of a+x under μ⊗μ is g(s)ds. For fixed child functions the parent expression is continuous in t into L¹(μ), by

    ||L_(t+δ)−L_t||₁ ≤ ||b||∞ ||g||₂ ||g_(c₁,c₂)(·−δ)−g_(c₁,c₂)||₂.

The unweighted parent expression is bounded by 2/λ μ-a.e. for EVERY fixed t. First this holds for Lebesgue-almost every t by the signed cap and Fubini; then extend in L¹(μ) using continuity and closedness of this bound. The same bound, times the product of child sup norms, dominates all marked expressions. Moreover replacing any one child function f by f' changes the parent expression in L¹(μ) by at most (2/λ)||f−f'||₁ times the other child sup norms. To see this, bound by the unweighted four-label measure with |f−f'| placed on that child; the marginal in each of the four roles satisfies the same cap by rerooting this single edge. Equality of the rerooted integration formulas holds for all t: for bounded product tests both are continuous in t and are the same disintegrated density Lebesgue-almost everywhere. This argument requires no Lebesgue density for μ itself.

Integrate from the leaves toward the root. At any vertex multiply its own test with the expressions supplied by its child edges. Induction using the uniform sup bounds, L¹ continuity in shift, and the L¹ stability in child functions shows every expression is bounded and jointly continuous in its shifts as an L¹(μ) function. Final root integration is continuous. Ordinary Fubini/disintegration or successive integration in the edge shifts proves that it is the claimed density. It has compact support. At t=0 the four-edge law of the preceding note gives L_0(1,1,1)=c μ-a.e. and its root marginal is μ after normalization. Dividing each transfer there by c gives precisely the conditional child probability kernel. Induction gives ρ_1(0)=c^k and the stated conditional tree law.

To finish (1), choose a smooth compact Fourier cutoff equal to one near zero, dilate it by a parameter R→∞, and compare the resulting continuum samples to the discrete fibers by Parseval on the frequency cube of side N. The cutoff error tends to zero in L² by Plancherel since ρ_F is bounded and compactly supported. Its inverse-transform approximation converges uniformly as well, since dilation yields an L¹ approximate identity and ρ_F is uniformly continuous. Both ρ_F and the original counts vanish outside a fixed spatial cube, so only O(N^k) samples enter the final uniform approximation. The outer Fourier bound and compact convergence give (1). For the window theorem choose T/N→0 slowly enough that all mean-square errors under consideration are o((T/N)^k), with T/m²→∞. Chebyshev and a diagonal argument give the claimed exceptional sets. Discarding repeated shifts and shifts in A−A costs o(T^k). Product tests are dense among continuous tests on the compact label cube.

The surplus of one vertex over three times the number of independent shift equations supplies the off-principal gain. Identifying vertices around a cycle can remove that surplus. The proof above does not determine the individual fiber counts of cyclic patterns or the microscopic correlations of a specified pair of labels.
