# Cross-block six-site mismatches in compact rotations and two-step models

Let B_j⊂[0,M_j] and C_j⊂[0,N_j] be rich integer B₃ blocks of sizes m_j≥ηM_j^(1/3), n_j≥ηN_j^(1/3), with both lengths tending to infinity. They may be disjoint windows of a single set, and their lengths may diverge at unrelated rates. Sample four b-vertices and two c-vertices independently and uniformly. Set

    s_j=(b₁+b₂−b₃−b₄)−(c₁−c₂).

For disjoint blocks of the same B₃ set, integer equality s_j=0 forces c₁=c₂ and equality of the two unordered b-pairs by the exact three-term condition. The following statement shows quantitatively what fixed rotation tests see instead.

Let K be a compact metrizable abelian group and ω∈K generate a dense cyclic subgroup. Every weak limit of the distribution of s_j ω has a **continuous positive-definite density f relative to Haar probability**, with f(0)≥1 and ‖f‖∞≤C_η. This includes all fixed finite cyclic congruences and all fixed finite-dimensional Kronecker tori. It also applies simultaneously to the entire profinite completion with ω=1. The density at zero can depend on the limiting blocks.

## Mixed triple sums and the horizontal spectrum

Take a subsequence on which the laws of bω and cω converge to σ and τ. For one rich block of length M and size m, at most six ordered triples give any ordinary integer sum. Its rotation triple convolution is therefore dominated by

    (6/m³) ∑_(t=0)^(3M) δ_(tω).

By equidistribution of the full integers on K and m³≥η³M, every weak limit σ obeys σ*σ*σ≤C_η Haar. The same holds for τ. Consequently σ̂,τ̂∈ℓ⁶ of the discrete character group: the squared L² norm of the triple density is at most its L∞ bound times its unit mass. Translated integer windows introduce harmless rotations, and the upper bound on a continuous test is uniform over such translations by compact uniquely ergodic rotation.

The mixed triple σ*σ*τ has an L² density by Hölder on the Fourier side,

    ∑ |σ̂|⁴ |τ̂|² ≤ (∑ |σ̂|⁶)^(2/3)(∑ |τ̂|⁶)^(1/3) ≤ C_η.

Its autocorrelation is exactly the limiting mismatch distribution, since s_j is the difference of two independently sampled identically distributed mixed triples after relabeling the c-vertices. The displayed coefficients are nonnegative and absolutely summable. Their Fourier series converges uniformly to a continuous positive-definite function, with value at zero equal to the displayed sum, at least the trivial character contribution 1. The reasoning does not require σ,τ themselves to have densities.

One also has a uniform bound on actual samples without taking a limit. For any identity neighborhood U⊂K and any measurable V with positive Haar mass and V−V⊂U, use ψ=(1_V*1_(−V))/Haar(V). It is between zero and one, supported in the closure of V−V, and has nonnegative Fourier coefficients with trivial coefficient Haar(V). Choose V with closure(V−V)⊂U. Since the mismatch law is an autocorrelation, its expectation of ψ is ≥Haar(V), at every finite size. In a fixed torus this supplies a constant times the volume of a sufficiently small box neighborhood. Conditioning on all four b's and both c's being distinct within each block changes probabilities by O(1/m_j+1/n_j). If blocks overlap, dropping also the cross-block equality pairs costs at most O(1/max(m_j,n_j)) for independently chosen vertices. Thus properly distinct configurations retain the limiting guarantee.

## Fixed nonlinear compact models

Use the integral bilinear two-step presentation in [CrossBlockNilrotationRecurrence.md](CrossBlockNilrotationRecurrence.md), with full vertical commutator span and rationally independent 1,ω₁,…,ω_r. Observe g^(s_j)x₀ at any fixed basepoint. Every weak limit is absolutely continuous on the whole nilmanifold, with density equal to the continuous horizontal density f translated by the horizontal coordinate of x₀, and constant on each vertical fiber.

For a nontrivial vertical Fourier mode freeze four of the six endpoints, leaving one positive b and one signed c (or a pair within a block) as the varying inputs to its bracket expansion. Both remaining blocks are rich. The surviving nilcharacter is the same diffuse pair phase as before, with an arbitrary integer translation from the frozen endpoints. Its uniform pair cancellation applies. Coordinate-wall errors remain uniformly small by the angular nonconcentration of either varied block. This gives Haar conditional distribution on vertical fibers; the already proved horizontal Fourier formula supplies f. The conclusion continues to hold after discarding all endpoint coincidences.

In particular, every fixed neighborhood of the basepoint has a positive lower proportion of genuine nontrivial four-versus-two differences returning to it. A uniform lower bound for a small product chart is obtained by a nonnegative continuous vertical test of fixed positive fiber integral and a horizontal bump ψ as above. The integer mismatch can thus be well separated from exact zero while its images in every fixed model here have ordinary Haar-scale density at the identity.

## A finite-modulus bound when the modulus grows

For integer q≥1, the proof also gives without any limit

    1/q ≤ Pr(s_j≡0 mod q)
       ≤ (C_η/q)(1+q/M_j)^(2/3)(1+q/N_j)^(1/3).

In fact any congruence class contains at most 1+3M/q ordinary triple sums from a block of length M, each of multiplicity ≤6. Therefore q times the squared ℓ² norm of its triple-sum probability vector is ≤C_η(1+q/M). Apply Hölder to the two finite Fourier transforms and use the exact nonnegative Fourier formula at residue zero. In the range q≤min(M_j,N_j) the probability has order 1/q uniformly across both scales. To omit degenerate exact representations for disjoint blocks of a common B₃ sequence, subtract their exact probability (2m_j−1)/(m_j³ n_j), obtained by matching the c-vertices and the unordered b-pairs. This is smaller than the main lower bound when q=o(m_j² n_j).

All statements here distinguish approximate compact returns from exact equality over Z. They do not close the unrestricted conjecture and are not kernel formalizations of the harmonic-analysis steps.
