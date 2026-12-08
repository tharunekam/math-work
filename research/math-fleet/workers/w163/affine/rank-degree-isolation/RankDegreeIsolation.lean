import Mathlib

namespace W163.RankDegreeIsolation

def edge (b u v : Bool) : Bool := b ^^ u ^^ v

theorem star_reconstruct : ∀ buv bau bav ta tu tv : Bool,
    edge bau ta tu = false →
    edge bav ta tv = false →
    edge buv bau bav = false →
    edge buv tu tv = false := by decide

theorem star_extract : ∀ buv bau bav ta tu tv : Bool,
    edge bau ta tu = false →
    edge bav ta tv = false →
    edge buv tu tv = false →
    edge buv bau bav = false := by decide

theorem row_cancel : ∀ q1 q2 q3 pa pu pv : Bool,
    edge (edge q1 pu pv) (edge q2 pa pu) (edge q3 pa pv) =
    edge q1 q2 q3 := by decide

theorem star_criterion {α : Type*} (A : Set α) (a : α) (ha : a ∈ A)
    (b : α → α → Bool) (t : α → Bool) :
    (∀ u ∈ A, ∀ v ∈ A, edge (b u v) (t u) (t v) = false) ↔
    ((∀ u ∈ A, edge (b a u) (t a) (t u) = false) ∧
     (∀ u ∈ A, ∀ v ∈ A, edge (b u v) (b a u) (b a v) = false)) := by
  constructor
  · intro h
    refine ⟨fun u hu => h a ha u hu, ?_⟩
    intro u hu v hv
    exact star_extract _ _ _ _ _ _ (h a ha u hu) (h a ha v hv) (h u hu v hv)
  · rintro ⟨hs, hc⟩ u hu v hv
    exact star_reconstruct _ _ _ _ _ _ (hs u hu) (hs v hv) (hc u hu v hv)

theorem isolate {α : Type*} [DecidableEq α] (P L : α → Bool) (F : Set α) (z : α)
    (hP : P z = true) (hL : L z = true)
    (hSupport : ∀ x, P x = true → x ∈ F)
    (hOff : ∀ x ∈ F, x ≠ z → L x = false) :
    ∀ x, (P x && L x) = decide (x = z) := by
  intro x
  by_cases hx : x = z
  · subst x
    simp [hP, hL]
  · cases hp : P x with
    | false => simp [hp, hx]
    | true =>
      have hl := hOff x (hSupport x hp) hx
      simp [hp, hl, hx]

open scoped BigOperators

theorem delta_independent {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (E : Submodule (ZMod 2) (α → ZMod 2))
    (z : ι → α) (v : ι → E)
    (hv : ∀ i j, (v i : α → ZMod 2) (z j) = if i = j then 1 else 0) :
    LinearIndependent (ZMod 2) v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let ev : E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => (w : α → ZMod 2) (z i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := congrArg ev hg
  rw [map_sum, map_zero] at h
  simp only [map_smul] at h
  have hcalc : ∀ j, ev (v j) = if j = i then 1 else 0 := fun j => hv j i
  simpa [hcalc, smul_ite, smul_eq_mul] using h

theorem delta_dimension {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (E : Submodule (ZMod 2) (α → ZMod 2)) [Module.Finite (ZMod 2) E]
    (z : ι → α) (v : ι → E)
    (hv : ∀ i j, (v i : α → ZMod 2) (z j) = if i = j then 1 else 0) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) E :=
  (delta_independent E z v hv).fintype_card_le_finrank

#print axioms star_reconstruct
#print axioms star_extract
#print axioms row_cancel
#print axioms star_criterion
#print axioms isolate
#print axioms delta_independent
#print axioms delta_dimension

end W163.RankDegreeIsolation
