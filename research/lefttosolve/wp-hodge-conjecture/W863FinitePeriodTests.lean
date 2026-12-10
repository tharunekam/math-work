import W863OrdinaryHodge
import W863ProjectiveBetti
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! A finite family of *registered* off-diagonal tests detects every rational
ordinary Hodge class simultaneously. No assertion that such a class has
algebraic support is used or proved. -/

namespace W863FinitePeriodTests

open Module OMA.S_wp_hodge_conjecture W863OrdinaryPeriods W863OrdinaryHodge
open W863SingularClasses

/-- Descending through strict kernel cuts controls the number of selected
maps by the codimension of the full common kernel. The target module need
not be finite-dimensional (as is relevant to complex values over ℚ). -/
theorem select_kernels {V W I : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] [AddCommGroup W] [Module ℚ W]
    (F : I → V →ₗ[ℚ] W) (K : Submodule ℚ V) (full : ∀ z, z ∈ K ↔ ∀ i, F i z = 0) :
    ∃ S : Finset I, S.card + finrank ℚ K ≤ finrank ℚ V ∧
      ∀ z, z ∈ K ↔ ∀ i ∈ S, F i z = 0 := by
  classical
  have build (r : ℕ) : ∀ P : Submodule ℚ V, finrank ℚ P = r → K ≤ P →
      ∃ S : Finset I, S.card + finrank ℚ K ≤ r ∧
        ∀ z ∈ P, z ∈ K ↔ ∀ i ∈ S, F i z = 0 := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro P rank inc
      by_cases terminal : P ≤ K
      · have eqn : K = P := le_antisymm inc terminal
        refine ⟨∅, ?_, fun z hz => ?_⟩
        · simp only [Finset.card_empty, zero_add]
          exact Nat.le_of_eq ((congrArg (fun L : Submodule ℚ V => finrank ℚ L) eqn).trans rank)
        · exact ⟨fun _ i hi => (Finset.notMem_empty i hi).elim, fun _ => terminal hz⟩
      · have witness : ∃ z ∈ P, z ∉ K := by
          by_contra! no
          exact terminal (fun z hz => no z hz)
        obtain ⟨v, hv, outside⟩ := witness
        have some : ∃ i, F i v ≠ 0 := by
          by_contra! no
          exact outside ((full v).mpr no)
        obtain ⟨i, hi⟩ := some
        let Q := P ⊓ LinearMap.ker (F i)
        have stays : K ≤ Q := fun z hz => ⟨inc hz, (full z).mp hz i⟩
        have proper : Q < P := by
          apply lt_of_le_of_ne inf_le_left
          intro eqn
          have qv : v ∈ Q := by
            have same : Q = P := eqn
            rw [same]
            exact hv
          exact hi qv.2
        have drop : finrank ℚ Q < r := rank ▸ Submodule.finrank_lt_finrank_of_lt proper
        obtain ⟨S, count, tests⟩ := ih _ drop Q rfl stays
        refine ⟨insert i S, ?_, fun z hz => ?_⟩
        · have bound := Finset.card_insert_le i S
          omega
        · constructor
          · intro h a _
            exact (full z).mp h a
          · intro h
            have qz : z ∈ Q := ⟨hz, h i (Finset.mem_insert_self _ _)⟩
            exact (tests z qz).mpr fun a ha => h a (Finset.mem_insert_of_mem ha)
  obtain ⟨S, size, detects⟩ := build _ ⊤ rfl le_top
  exact ⟨S, by simpa only [finrank_top] using size, fun z => detects z Submodule.mem_top⟩

abbrev Test {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) :=
  {ω : AmbientForm (HSpace n) (2*k) // OffDiagonalTest X d k ω}

theorem finite_tests {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (k : ℕ) :
    ∃ T : Finset (Test X d k),
      T.card + finrank ℚ (diagonal hX k) ≤ finrank ℚ (rationalHomology (2*k) X) ∧
        ∀ z : rationalHomology (2*k) X, z ∈ diagonal hX k ↔
          ∀ t ∈ T, ordinaryPeriod hX t.property z = 0 := by
  let : FiniteDimensional ℚ (rationalHomology (2*k) X) := W863ProjectiveBetti.finite hX (2*k)
  apply select_kernels (fun t : Test X d k => ordinaryPeriod hX t.property) (diagonal hX k)
  intro z
  rw [mem_diagonal]
  exact ⟨fun all t => all t.val t.property, fun all ω ht => all ⟨ω, ht⟩⟩

/-- The selected elements are actual ambient forms, all satisfying the
unchanged registration test. Testing a class against these finitely many
periods is equivalent to testing it against *every* registered form. -/
theorem finite_forms {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (k : ℕ) :
    ∃ S : Finset (AmbientForm (HSpace n) (2*k)),
      S.card + finrank ℚ (diagonal hX k) ≤ finrank ℚ (rationalHomology (2*k) X) ∧
      (∀ ω ∈ S, OffDiagonalTest X d k ω) ∧
      ∀ z : rationalHomology (2*k) X,
        (∀ (ω : AmbientForm (HSpace n) (2*k)) (ht : OffDiagonalTest X d k ω),
          ordinaryPeriod hX ht z = 0) ↔
        ∀ ω ∈ S, ∀ ht : OffDiagonalTest X d k ω, ordinaryPeriod hX ht z = 0 := by
  classical
  obtain ⟨T, count, detects⟩ := finite_tests hX k
  let e : Test X d k ↪ AmbientForm (HSpace n) (2*k) := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨T.map e, by simpa only [Finset.card_map] using count, ?_, ?_⟩
  · intro ω hω
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hω
    exact t.property
  · intro z
    constructor
    · intro all ω _ ht
      exact all ω ht
    · intro passed
      apply (mem_diagonal hX k z).mp
      apply (detects z).mpr
      intro t ht
      exact passed t.val (Finset.mem_map.mpr ⟨t, ht, rfl⟩) t.property

end W863FinitePeriodTests
