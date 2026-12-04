import ExponentialBoard
import GhostStatistic

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostOrdinaryDistinct

open WastlundGhostStatistic WastlundGhostDeletion WastlundExponentialBoard

abbrev Board (m n : ℕ) := Fin m → Fin n → ℝ
abbrev Support (m n : ℕ) := Finset (Edge (Fin m) (Fin n))

def linearCost {m n : ℕ} (s : Support m n) : Board m n →ₗ[ℝ] ℝ where
  toFun a := amount a (fun _ => 0) s
  map_add' a b := by
    unfold amount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨o,j⟩ _
    cases o <;> simp
  map_smul' c a := by
    unfold amount
    change _ = c * ∑ e ∈ s, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨o,j⟩ _
    cases o <;> simp

private theorem indicator {m n : ℕ} (s : Support m n) (r : Fin m) (j : Fin n) :
    linearCost s (fun i c => if (some i,c) = (some r,j) then 1 else 0) =
      if (some r,j) ∈ s then 1 else 0 := by
  classical
  change (∑ e ∈ s, e.1.elim (0:ℝ)
    (fun i => if (some i,e.2) = (some r,j) then 1 else 0)) = _
  calc
    _ = ∑ e ∈ s, if (some r,j) = e then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      rintro ⟨o,c⟩ _
      cases o <;> simp [eq_comm]
    _ = _ := by simp

theorem boardAC (m n : ℕ) : boardLaw m n ≪ (volume : Measure (Board m n)) := by
  rw [boardDensity]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- Any two different ordinary physical supports tie on a zero-volume
hyperplane of the actual curried board; ghost costs play no role here. -/
theorem nullTie {m n : ℕ} (s t : Support m n) (hs : enabled (∅ : Set (Fin n)) s)
    (ht : enabled (∅ : Set (Fin n)) t) (hne : s ≠ t) :
    (volume : Measure (Board m n)) {a | linearCost s a = linearCost t a} = 0 := by
  classical
  let L := linearCost s - linearCost t
  have hk : L.ker ≠ ⊤ := by
    intro htop
    have heq (a : Board m n) : linearCost s a = linearCost t a := by
      have h : a ∈ L.ker := by rw [htop]; exact Submodule.mem_top
      exact sub_eq_zero.mp h
    apply hne
    ext e
    obtain ⟨o,j⟩ := e
    cases o with
    | none => exact ⟨fun h => (hs j h).elim,fun h => (ht j h).elim⟩
    | some r =>
      have h := heq (fun i c => if (some i,c) = (some r,j) then 1 else 0)
      rw [indicator,indicator] at h
      by_cases h₁ : (some r,j) ∈ s <;> by_cases h₂ : (some r,j) ∈ t <;>
        simp [h₁,h₂] at h ⊢
  have he : {a : Board m n | linearCost s a = linearCost t a} = (L.ker : Set (Board m n)) := by
    ext a; change _ ↔ linearCost s a-linearCost t a=0; exact sub_eq_zero.symm
  rw [he]; exact Measure.addHaar_submodule volume L.ker hk

theorem ordinaryDistinct (m n : ℕ) :
    ∀ᵐ a ∂boardLaw m n, ∀ s t : Support m n, enabled (∅ : Set (Fin n)) s →
      enabled (∅ : Set (Fin n)) t → ∀ x : Fin n → ℝ, amount a x s = amount a x t → s=t := by
  classical
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro t
  by_cases hs : enabled (∅ : Set (Fin n)) s
  · by_cases ht : enabled (∅ : Set (Fin n)) t
    · by_cases he : s=t
      · exact Filter.Eventually.of_forall fun _ _ _ _ _ => he
      · have hz := boardAC m n (nullTie s t hs ht he)
        have hn : ∀ᵐ a ∂boardLaw m n, linearCost s a ≠ linearCost t a := by
          rw [ae_iff]; simpa using hz
        filter_upwards [hn] with a ha
        intro _ _ x h
        apply False.elim (ha _)
        calc
          linearCost s a = amount a x s :=
            samePrice ∅ a (fun _ => (0:ℝ)) x (fun _ h => h.elim) s hs
          _ = amount a x t := h
          _ = linearCost t a :=
            samePrice ∅ a x (fun _ => (0:ℝ)) (fun _ h => h.elim) t ht
    · exact Filter.Eventually.of_forall fun _ _ h => (ht h).elim
  · exact Filter.Eventually.of_forall fun _ h => (hs h).elim

end WastlundGhostOrdinaryDistinct
