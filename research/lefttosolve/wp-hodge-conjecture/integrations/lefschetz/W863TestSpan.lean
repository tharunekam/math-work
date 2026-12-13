import W863IntrinsicClassSum

/-! The linear span of registered test cohomology classes, and its
annihilator on rational homology. A Hodge comparison may use a one-way
inclusion into this span; actual Hodge decomposition is not assumed. -/
namespace W863TestSpan

open OMA.S_wp_hodge_conjecture W863OrdinaryHodge W863OrdinaryPeriods
open W863RegisteredPeriodClass W863HomologyImage W863SingularClasses
open AlgebraicTopology.Singular W863IntrinsicClassSum W863ProjectiveAtlas
open W863LocalChartForms W863IntrinsicPeriod
open scoped ContDiff BigOperators

variable {n d : ℕ} {X : Set (HSpace n)}

/-- The complex span of the actual registered test classes. -/
noncomputable def testSpan (hX : SmoothProj n d X) (k : ℕ) :
    Submodule ℂ (Cohomology ℂ (TopCat.of X) (2*k)) :=
  Submodule.span ℂ {u | ∃ (testForm : AmbientForm (HSpace n) (2*k))
    (ht : OffDiagonalTest X d k testForm), u = ofTest hX ht}

theorem mem_diagonal_iff_annihilates_span (hX : SmoothProj n d X) (k : ℕ)
    (z : rationalHomology (2*k) X) :
    z ∈ diagonal hX k ↔
      ∀ u ∈ testSpan hX k,
        cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
          (qToCHomology (TopCat.of X) (2*k) z) = 0 := by
  let q : Homology ℚ (TopCat.of X) (2*k) := z
  let v : Homology ℂ (TopCat.of X) (2*k) :=
    qToCHomology (TopCat.of X) (2*k) q
  let E : Cohomology ℂ (TopCat.of X) (2*k) →ₗ[ℂ] ℂ :=
    { toFun := fun u => cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u v
      map_add' := by
        intro a b
        rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro a u
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  change z ∈ diagonal hX k ↔ ∀ u ∈ testSpan hX k, E u = 0
  constructor
  · intro hz u hu
    have hle : testSpan hX k ≤ LinearMap.ker E := by
      apply Submodule.span_le.mpr
      intro a ha
      obtain ⟨testForm, ht, rfl⟩ := ha
      exact LinearMap.mem_ker.mpr
        ((evaluate hX ht z).trans ((mem_diagonal hX k z).mp hz testForm ht))
    exact LinearMap.mem_ker.mp (hle hu)
  · intro hz
    apply (mem_diagonal hX k z).mpr
    intro testForm ht
    have hm : ofTest hX ht ∈ testSpan hX k :=
      Submodule.subset_span ⟨testForm, ht, rfl⟩
    exact (evaluate hX ht z).symm.trans (hz _ hm)

variable {k : ℕ} {ι : Type*}

/-- A class admitting a period comparison with a finite sum of actual
compatible closed pure off-diagonal chart representatives is in the test span. -/
theorem mem_span_of_intrinsic_comparison
    (hX : SmoothProj n d X) (hclosed : IsClosed X)
    (I : Finset ι) (a b : ι → ℕ)
    (β : ι → Data d X → AmbientForm (HChartSpace d) (2*k))
    (hs : ∀ i c, ContDiffOn ℝ ∞ (β i c) c.U)
    (hc : ∀ i, Compatible (β i))
    (degree : ∀ i, a i + b i = 2*k) (off : ∀ i, a i ≠ b i)
    (closed : ∀ i (c : Data d X) p, p ∈ c.U → extDeriv (β i c) p = 0)
    (weighted : ∀ i (c : Data d X) p, p ∈ c.U → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ v : Fin (2*k) → HChartSpace d,
      β i c p (fun t => z • v t) = (z^(a i) * (star z)^(b i)) * β i c p v)
    {form : AmbientForm (HSpace n) (2*k)}
    (hf : Extends (∑ i ∈ I, β i) form)
    (u : Cohomology ℂ (TopCat.of X) (2*k))
    (compare : ∀ (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c),
      IsSmoothChain c → ∀ hz : IsCycle c,
      cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
        (qToCHomology (TopCat.of X) (2*k) (supportedClass (2*k) X c hx hz)) =
        period form c) :
    u ∈ testSpan hX k := by
  classical
  obtain ⟨A, ht, _, h⟩ :=
    exists_tests_and_characterization hX hclosed I a b β hs hc degree off closed weighted hf
  rw [(h u).mp compare]
  exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨A i, ht i, rfl⟩)

end W863TestSpan
