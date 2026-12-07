# Signed translations beyond 6.7272 log n at every congruence level

Let G(n)=SL₂(ℤ/n) with the registered four signed marks S,S⁻¹,T,T⁻¹. Write gₙ(d) for the original number of matrices at word distance d. For every sufficiently large n the ball of radius floor(6.7272 log n) misses n−o(n) points of each of the two circles {Tᵏ} and {−Tᵏ}. Consequently liminf diam(G(n))/log n ≥ 6.7272. The following estimates hold for each individual signed sphere and also for the exterior of its ball. Constants are absolute within each row.

| c | gₙ(floor(c log n)) |
| --- | --- |
| 6 | ≫ n^1.455 |
| 6.70 | ≫ n^1.0166 |
| 6.72 | ≫ n^1.0044 |
| 6.725 | ≫ n^1.0013 |
| 6.727 | ≫ n^1.00012 |
| 6.7272 | ≫ n |

These strengthen the single-run scalar moment estimates in uniform-diameter-and-spheres-beyond-6716.md. They apply to every modulus, including composite prime powers. Adjacent original ranks in the transition region remain open.

## The positive integral core and a finite-dimensional norm moment

Fix θ a positive integer and ρ>1. Let R=[[1,1],[0,1]], J=[[0,1],[1,0]], L=JRJ and Cₖ=RᵏJ=[[k,1],[1,0]]. Up to at most two orthogonal S factors and a central sign, every signed integral matrix has a positive L,R core, with alternating successive run types and positive run lengths k₁,…,kₕ. Its operator norm equals that of Cₖ₁⋯Cₖₕ: multiplication by the intermediate J's changes each alternate upper triangular run to a lower triangular one, and any remaining end factors J are orthogonal. There are only two possible initial run types and finitely many signed endpoint choices. The free-product normal form and exact positive-core word length are established in ../structure/congruence-counting/typical-prefixes.md. In particular |W| ≥ Σ(kᵢ+1)−3 in the signed group, since passing to the projective quotient can only decrease length.

For positive coefficients bᵢ put P(u,v)=Σᵢ binom(θ,i)bᵢ u^(θ−i)v^i. Define the linear operator ℒP(u,v)=Σₖ≥₁ρ^(−k−1)P(ku+v,u). In the same normalized monomial basis the new coefficient at j equals

    (Tb)ⱼ = Σ_(i=0)^(θ−j) binom(θ−j,i) bᵢ S_(θ−j−i),
    Sₘ = Σ_(k≥1) kᵐ ρ^(−k−1).

Indeed binom(θ,i)binom(θ−i,j)/binom(θ,j)=binom(θ−j,i). If Tb≤q b coordinatewise for some q<1, positivity gives ℒʰP(1,1)≤qʰP(1,1). For every nonnegative 2×2 matrix M, its operator norm is bounded by the sum of its entries; therefore ||M||₂^θ ≤ P(M(1,1))/minᵢ bᵢ. The sum defining ℒʰ enumerates all ordered sequences of h lengths (reversing their order is a bijection). Summing in h and accounting for the bounded normal-form factors gives the integral moment

    Σ_(W∈SL₂(ℤ)) ||W||₂^θ ρ^(−|W|) < ∞.

Each W here is one signed integral matrix. Multiple geodesic spellings of the same matrix introduce no further multiplicity. In particular the number of distinct W with |W|≤d and ||W||₂≥M is O(ρᵈ/M^θ).

## The exact contraction and its independent check

For (θ,ρ)=(33,21791) and (69,940907378) the file borel-census/symmetric-power-vectors.json gives an integer vector b of length θ+1 and its exact positive-cone contraction. Running node symmetric-power-norm-moment.mjs from this directory recomputes all 104 coefficient inequalities by integer arithmetic. The coefficients were found by numerical iteration; the supplied integers alone imply the bounds.

| θ | ρ | maxⱼ (Tb)ⱼ/bⱼ bounded above by | log ρ bounded above by |
| --- | --- | --- | --- |
| 33 | 21791 | 0.999970680 | 9.9892524 |
| 69 | 940907378 | 0.999991979 | 20.6623553 |

For D=ρ(ρ−1)^(θ+1), one has D S₀=(ρ−1)^θ. For m≥1 let Aₘ(j) be the Eulerian numbers, starting with A₁(0)=1 and zero outside 0≤j<m:

    A_(m+1)(j)=(j+1)Aₘ(j)+(m+1−j)Aₘ(j−1).
    D Sₘ = ρ(ρ−1)^(θ−m) Σⱼ Aₘ(j)ρ^(m−1−j).

This follows by differentiating the geometric series with x d/dx and putting x=1/ρ. Thus each component comparison is an integer comparison after multiplication by D. Taylor's lower sum for exp through degree 120 proves the stated rational upper bounds on log ρ. The same program multiplies out the strict margins defining all six rows.

## From integral matrices to original signed spheres

The primitive-vector congruence bound at 7cfe50fb0a9c5f1d220ff6ce4694407abf0d5db7 implies that if a signed integral W with |W|≤d has We₁≡u mod n but We₁≠u for a primitive integral u of norm at most H≤n/2, then ||W||₂ ≫ n²/((d+1)H). The same signed statement applies with u replaced by −u. There are ≫H² distinct reduced primitive columns of norm ≤H when H grows, each with exactly n modular determinant-one completions. For We₁=u in the integers the completions of length ≤d differ by right multiplication by powers Tᵏ with |k|≤2d; their exponent set has diameter ≤2d since |Tᵏ|=|k| in the integral group. This contributes at most 2d+1 points per column. The number of additional completions reached, across the entire chosen family of columns, is at most

    O((d+1)^θ ρᵈ H^θ n^(−2θ)).

Putting d=floor(c log n) and H comparable to n^s leaves ≫nH² exterior points as soon as c log ρ+(θ−2)s<1+2θ, with s<1. For s=0 take exactly the one column e₁ (and separately −e₁). Then the missed points are n−o(n) per sign. The six choices of (θ,c,s) and their exact rational margins are in the matched arithmetic certificate.

Uniform expansion of the signed congruence Cayley graphs gives gₙ(d)≫min(|B(d−1)|,|G(n)∖B(d−1)|). In the table |B(d−1)| already dominates n^1.455: take an injective integral ball of radius just less than log n/log α, where α=((3+√13)/2)^(1/4); its size grows like φʳ. This yields the displayed individual-rank lower bounds, without any assumption on where a mode occurs.
