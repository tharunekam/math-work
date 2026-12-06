import W863Periods
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! # Finite period tests on a prescribed finite-dimensional space of chains -/

namespace W863FinitePeriods

open OMA.S_wp_hodge_conjecture W863Periods

/-- On a finite-dimensional subspace, an arbitrary family of linear conditions
can be cut down to at most the dimension of the subspace. -/
theorem finite_submodule_tests {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (K : ι → Submodule ℚ V) (S : Submodule ℚ V) :
    ∃ tests : Finset ι, tests.card ≤ Module.finrank ℚ S ∧
      ∀ x ∈ S, (∀ i ∈ tests, x ∈ K i) ↔ ∀ i, x ∈ K i := by
  classical
  suffices aux : ∀ m : ℕ, ∀ P : Submodule ℚ V, Module.finrank ℚ P = m →
      ∃ tests : Finset ι, tests.card ≤ m ∧
        ∀ x ∈ P, (∀ i ∈ tests, x ∈ K i) ↔ ∀ i, x ∈ K i from
    aux _ S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P hdim
    by_cases all : ∀ x ∈ P, ∀ i, x ∈ K i
    · exact ⟨∅, by simp, fun x hx => ⟨fun _ => all x hx, fun _ i hi => by simp at hi⟩⟩
    · push_neg at all
      obtain ⟨x, hx, i, hxi⟩ := all
      have drop : Module.finrank ℚ (P ⊓ K i : Submodule ℚ V) < m := by
        rw [← hdim]
        apply lt_of_not_ge
        intro rev
        have eq : P ⊓ K i = P := Submodule.eq_of_le_of_finrank_le inf_le_left rev
        have hx' : x ∈ P ⊓ K i := eq.symm ▸ hx
        exact hxi hx'.2
      obtain ⟨smaller, hcard, detect⟩ := ih _ drop (P ⊓ K i) rfl
      refine ⟨insert i smaller, ?_, ?_⟩
      · have size := Finset.card_insert_le i smaller
        omega
      · intro y hy
        constructor
        · intro pass
          have cut : y ∈ P ⊓ K i := ⟨hy, pass i (Finset.mem_insert_self _ _)⟩
          exact (detect y cut).mp (fun j hj => pass j (Finset.mem_insert_of_mem hj))
        · exact fun pass j _ => pass j

/-- For every fixed finite-dimensional space of registered rational chains,
a finite set of actual off-diagonal forms detects the full period condition. -/
theorem finite_period_tests {n : ℕ} (X : Set (HSpace n)) (d k : ℕ)
    (D : Submodule ℚ (Chain (2 * k) (HSpace n))) [FiniteDimensional ℚ D] :
    ∃ tests : Finset {ω : AmbientForm (HSpace n) (2*k) // OffDiagonalTest X d k ω},
      tests.card ≤ Module.finrank ℚ D ∧
        ∀ c : D, (∀ ω ∈ tests, period ω.1 c.val = 0) ↔ c.val ∈ diagonalPeriods X d k := by
  classical
  let I := {ω : AmbientForm (HSpace n) (2*k) // OffDiagonalTest X d k ω}
  let K : I → Submodule ℚ D := fun ω => (periodFunctional ω.1).ker.comap D.subtype
  obtain ⟨tests, count, detect⟩ := finite_submodule_tests K (⊤ : Submodule ℚ D)
  refine ⟨tests, count.trans (Submodule.finrank_le _), ?_⟩
  intro c
  have eq := detect c (by simp)
  have member_iff (ω : I) : c ∈ K ω ↔ period ω.1 c.val = 0 := by
    change periodFunctional ω.1 c.val = 0 ↔ _
    rw [periodFunctional_apply]
  rw [mem_diagonalPeriods_iff]
  constructor
  · intro pass ω hω
    let test : I := ⟨ω, hω⟩
    exact (member_iff test).mp ((eq.mp (fun j hj => (member_iff j).mpr (pass j hj))) test)
  · intro pass ω _
    exact pass ω.1 ω.2

end W863FinitePeriods
