import PositivePhysicalProbeProbability
import OriginalModalVerticalFiber

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

def zipProbe {Z V : Type*} {t : ℕ} (a : Fin t → Z) (w : Fin t → V) : Fin t → Z × V :=
  fun j => (a j,w j)

def splitProbe {Z V : Type*} (t : ℕ) :
    (Fin t → Z × V) ≃ (Fin t → Z) × (Fin t → V) where
  toFun s := (fun j => (s j).1, fun j => (s j).2)
  invFun q := zipProbe q.1 q.2
  left_inv s := by funext j; rfl
  right_inv q := by cases q; rfl

/-- At one fixed physical tuple the full hidden-output probability is the
product of the actual individual input marginals. -/
theorem fixed_physical_probe_mass {Z V : Type*} [Fintype V]
    (P : Z × V → ℝ) {t : ℕ} (a : Fin t → Z) :
    (∑ w : Fin t → V, tupleWeight P (zipProbe a w)) =
      ∏ j : Fin t, ∑ v : V, P (a j,v) := by
  classical
  exact (Fintype.prod_sum (fun j (v : V) => P (a j,v))).symm

/-- The actual hidden labels can change with direction. Nevertheless one
common physical list of sites has a positive original good-tuple realization
on a quantitatively large set of those directions. -/
theorem common_physical_probe_projection {D Z V : Type*} [Fintype Z] [Nonempty Z]
    [Fintype V] (T : Finset D) (t : ℕ) (P : D → Z × V → ℝ)
    (good : D → (Fin t → Z × V) → Prop) {κ β : ℝ}
    (kp : 0 ≤ κ) (np : ∀ h i, 0 ≤ P h i)
    (cap : ∀ h ∈ T, ∀ z, (∑ v : V, P h (z,v)) ≤ κ)
    (positive : ∀ h ∈ T, β ≤ ∑ s : Fin t → Z × V,
      if good h s then tupleWeight (P h) s else 0) :
    ∃ (a : Fin t → Z) (B : Finset D), B ⊆ T ∧
      β*(T.card:ℝ) ≤ κ^t*(Fintype.card Z:ℝ)^t*B.card ∧
      ∀ h ∈ B, ∃ w : Fin t → V, good h (zipProbe a w) ∧
        0 < tupleWeight (P h) (zipProbe a w) := by
  classical
  let S (h : D) := univ.filter fun a : Fin t → Z =>
    ∃ w : Fin t → V, good h (zipProbe a w) ∧ 0 < tupleWeight (P h) (zipProbe a w)
  have pw (h : D) (s : Fin t → Z × V) : 0 ≤ tupleWeight (P h) s :=
    prod_nonneg (fun j _ => np h (s j))
  have cost (h : D) (hh : h ∈ T) : β ≤ κ^t*(S h).card := by
    let val (s : Fin t → Z × V) := if good h s then tupleWeight (P h) s else 0
    have fiber (a : Fin t → Z) : (∑ w : Fin t → V, val (zipProbe a w)) ≤
        if a ∈ S h then κ^t else 0 := by
      by_cases live : a ∈ S h
      · rw [if_pos live]
        calc
          _ ≤ ∑ w : Fin t → V, tupleWeight (P h) (zipProbe a w) := by
            apply sum_le_sum
            intro w _
            by_cases g : good h (zipProbe a w) <;> simp [val,g,pw]
          _ = _ := fixed_physical_probe_mass (P h) a
          _ ≤ ∏ _j : Fin t, κ := prod_le_prod (fun j _ => sum_nonneg (fun v _ => np _ _))
            (fun j _ => cap h hh (a j))
          _ = _ := by simp
      · rw [if_neg live]
        apply le_of_eq
        apply sum_eq_zero
        intro w _
        by_cases g : good h (zipProbe a w)
        · have zero : tupleWeight (P h) (zipProbe a w)=0 := le_antisymm
            (le_of_not_gt (fun pos => live (mem_filter.mpr ⟨mem_univ _,w,g,pos⟩))) (pw _ _)
          simp [val,g,zero]
        · simp [val,g]
    calc
      _ ≤ ∑ s : Fin t → Z × V, val s := positive h hh
      _ = ∑ q : (Fin t → Z) × (Fin t → V), val (zipProbe q.1 q.2) :=
        Fintype.sum_equiv (splitProbe t) _ _ (fun _ => rfl)
      _ = ∑ a : Fin t → Z, ∑ w : Fin t → V, val (zipProbe a w) := Fintype.sum_prod_type _
      _ ≤ ∑ a : Fin t → Z, if a ∈ S h then κ^t else 0 := sum_le_sum (fun a _ => fiber a)
      _ = _ := by simp [mul_comm]
  obtain ⟨a,many⟩ := E138Regularity.OriginalMixedMark.fixed_origin_total_heights T S
  let B := T.filter fun h => a ∈ S h
  refine ⟨a,B,filter_subset _ _,?_,?_⟩
  · have count : (∑ h ∈ T, ((S h).card:ℝ)) ≤ (Fintype.card Z:ℝ)^t*(B.card:ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fun] using many :
        (∑ h ∈ T, (S h).card) ≤ (Fintype.card Z)^t*B.card)
    calc
      _ = ∑ _h ∈ T, β := by simp [mul_comm]
      _ ≤ ∑ h ∈ T, κ^t*((S h).card:ℝ) := sum_le_sum cost
      _ = κ^t*(∑ h ∈ T, ((S h).card:ℝ)) := (mul_sum _ _ _).symm
      _ ≤ κ^t*((Fintype.card Z:ℝ)^t*(B.card:ℝ)) := mul_le_mul_of_nonneg_left count (pow_nonneg kp _)
      _ = _ := by ring
  · intro h hh
    exact (mem_filter.mp (mem_filter.mp hh).2).2

end E138Regularity.PhysicalProbeSampling
