# MO 485909 formalization design

The original question quantifies all semifinite von Neumann algebras with a normal semifinite faithful trace. It asks whether convergence in Lp norm and bilateral almost-uniform convergence imply right almost-uniform convergence when p ≥ 2. A concrete example at p = 2 refutes that implication. No unbounded operator occurs in the example. Every sequence term is a bounded operator of finite weighted Hilbert–Schmidt norm. The endpoint p = ∞ satisfies the implication immediately with cut e = 1. [Original definitions and question](https://mathoverflow.net/questions/485909/does-b-a-u-convergence-imply-a-u-convergence-for-l-p-norm-convergent-sequenc)

## Concrete signature

Use the dependent family of square complex matrices Bⱼ = Matrix (Fin (2^j)) (Fin (2^j)) ℂ. With the scoped L2 operator norm, take M = lp B ∞. This is the actual C*-algebra of uniformly operator-norm-bounded matrix families, with coordinatewise multiplication, adjoint, and the supremum norm. Under this scope ordinary matrix multiplication acts on column vectors through Matrix.toEuclideanCLM. All cuts in M are quantified via IsStarProjection, which means self-adjoint and idempotent.

For positive A define τ(A) by summing 2^(−j) times the ordinary, unnormalized matrix trace of Aⱼ. In formulas one can define the ENNReal-valued function on all A using ENNReal.ofReal applied to Re Tr(Aⱼ) while invoking its trace properties only on positive elements. Set E₂(x) = τ(x* x), where x* denotes the adjoint. This is the squared noncommutative L2 norm. Test bilateral and right convergence in the actual lp B ∞ norm. The following signature is a design, not compiled Lean.

```lean
BAU0 x := ∀ ε : ℝ, 0 < ε → ∃ e : M,
  IsStarProjection e ∧ τ (1 - e) < ENNReal.ofReal ε ∧
  Tendsto (fun n => ‖e * x n * e‖) atTop (𝓝 0)

AU0 x := ∀ ε : ℝ, 0 < ε → ∃ e : M,
  IsStarProjection e ∧ τ (1 - e) < ENNReal.ofReal ε ∧
  Tendsto (fun n => ‖x n * e‖) atTop (𝓝 0)

main : ∃ x : ℕ → M,
  (∀ n, E₂ (x n) < ⊤) ∧
  Tendsto (fun n => E₂ (x n)) atTop (𝓝 0) ∧
  BAU0 x ∧ ¬ AU0 x
```

A checker that requires the positive-polarity statement of the conjecture could instead phrase the specialization as a universal implication over x : ℕ → M and submit the witness as a disproof. The statement comments must identify the specialization and the source quantifiers. The counterexample above is logically sufficient to answer the universal source assertion. For a formalization intended to check the entire analytic category qualification, also include the model and trace certificates described below.

## Exact test of each quantifier

For n ≥ 1, write n = 2^j + k with 0 ≤ k < 2^j. Let xₙ be the block-single family supported at j with matrix E₀ₖ. The term at zero may be zero. This enumeration lists every k in every stage and makes j tend to infinity. A combinatorial alternative is indexing by the cumulative cardinality of the preceding blocks, then transporting that enumeration to ℕ.

The energy of xₙ is 2^(−j), since xₙ* xₙ is the coordinate projection Eₖₖ in block j. For the bilateral cut take eⱼ = I for j < J and eⱼ = I − E₀₀ thereafter. It is an orthogonal projection in each block, bounded by one. The lost trace is 2^(1−J) and the left product e xₙ vanishes from stage J onward.

For the negative conclusion fix ε = 1/2 and quantify over every projection e : M with τ(1−e) < ε. Each individual term of the nonnegative series is below 1/2. Thus Re Tr(eⱼ) > 2^j/2. Some diagonal entry satisfies Re (eⱼ)ₖₖ > 1/2. Applying E₀ₖ eⱼ to coordinate vector δₖ shows its operator norm is at least |(eⱼ)ₖₖ| > 1/2. The global norm dominates each block norm. This excludes convergence to zero on a subsequence that takes one k from every j. This argument covers nondiagonal orthogonal projections and requires no spectral decomposition or square root identity.

## What makes the example a semifinite von Neumann example

On the Hilbert direct sum H = ⊕₂ ℂ^(2^j), let Pⱼ be the orthogonal block projections. The commutant {Pⱼ : j ∈ ℕ}' consists exactly of the uniformly bounded block-diagonal operators. Restricting such an operator to a block and acting by each bounded block family give mutually inverse, adjoint-preserving, isometric algebra maps. Thus M is a concrete von Neumann algebra. The norm equality follows from the upper bound on each block and tests on unit vectors supported in any single block.

The finite weighted traces are additive and positively homogeneous on positive elements. For z in M, cyclicity on each matrix algebra yields τ(z*z) = τ(zz*). A positive A with zero trace has each block positive with zero ordinary trace, hence zero. If a bounded increasing net Aᵢ of positive operators has supremum A, then for every block basis vector ξ the quadratic forms ⟨Aᵢξ,ξ⟩ increase to ⟨Aξ,ξ⟩. Finite partial block traces therefore increase to those of A. Taking the supremum over finite blocks yields τ(A) = supᵢ τ(Aᵢ), which proves normality. For semifiniteness take the central projection Q_F onto a finite set of blocks and let F increase. Then 0 ≤ Q_F A ≤ A, τ(Q_F A) < ∞, and the τ(Q_F A) increase to τ(A). This includes positive A with infinite trace.

A leaner certificate for normality uses bounded monotone strong convergence as its defining test. In the block realization this implies convergence of each diagonal quadratic form, and finite partial sums commute with the resulting directed suprema. If the implementation states the test only for monotone sequences, it must also justify equivalence with the directed-net definition for this separably acting algebra.

## Pinned mathlib and review boundary

- Analysis/CStarAlgebra/Matrix.lean supplies scoped Matrix.Norms.L2Operator, Matrix.instCStarAlgebra and Matrix.toEuclideanCLM. The elementwise sup norm and the row-sum norm would change the mathematical statement.
- Analysis/CStarAlgebra/lpSpace.lean equips lp B ∞ with its C*-algebra structure. Analysis/Normed/Lp/lpSpace.lean supplies memℓp_infty_iff, lp.norm_apply_le_norm, lp.single and lp.norm_single.
- Algebra/Star/StarProjection.lean supplies IsStarProjection. Matrix.PosSemidef.trace_nonneg, Matrix.PosSemidef.trace_eq_zero_iff and Matrix.trace_mul_comm supply finite-block trace facts in the matrix libraries.
- Analysis/InnerProductSpace/l2Space.lean constructs the Hilbert direct sum, including lp.inner_single_left and lp.inner_single_right. Analysis/VonNeumannAlgebra/Basic.lean supplies the concrete bicommutant structure and a commutant construction for an already bundled von Neumann algebra. For a set of block projections, use StarSubalgebra.centralizer and Set.centralizer_centralizer_centralizer. Show the set is closed under adjoint so the star centralizer has the desired carrier.
- I found no ready operator-algebra package in this pin that instantiates the entire weighted direct product with its faithful normal semifinite trace, or an abstract noncommutative L2 space that can directly absorb the terms. The typeclass CStarAlgebra alone does not prove the von Neumann identification. The identification of E₂ with the bounded part of the source L2 norm follows from its defining formula.

A product-level theorem with the two true convergence definitions and every cut quantified is the actual counterexample in standard concrete coordinates. If the bridge above is left as prose, the accurate receipt is “Lean proved the block-matrix witness, with the operator-algebra identification justified separately.” A complete kernel-verified version of the bridge additionally needs the Hilbert representation and centralizer equality, plus trace traciality, faithfulness, normality and semifiniteness as genuine properties. These are distinct deliverables. Merely declaring those laws as hypotheses, restricting cuts to coordinate deletions, or proving a row-norm inequality in isolation would leave the requested implication unanswered.

Expected effort is lowest for the analytic witness in the product coordinates. Finite block trace identities and truncation are moderate. The faithful isometric Hilbert representation and the normality statement for directed nets require the most additional infrastructure. No line count or build-time estimate has been validated. This audit did not compile or modify Lean files.
