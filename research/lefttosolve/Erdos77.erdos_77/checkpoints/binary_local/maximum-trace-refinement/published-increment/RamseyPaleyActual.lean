import RamseyPaleySlices
import RamseyPaleyCompression

namespace Erdos77PaleyLovasz

open Erdos77PaleyBase Erdos77PaleyCompression

instance compatibleDecidable (a b : Letter) : Decidable (compatible a b) := by
  cases a <;> cases b <;> unfold compatible <;> infer_instance

def ofIndex (i : Fin 7) : Letter :=
  if h : i.val < 5 then .inl ⟨i.val,h⟩ else if i.val = 5 then .inr 0 else .inr 1

private theorem finite_compatibility : ∀ i j : Fin 7,
    compatible (ofIndex i) (ofIndex j) ↔ smallHit i.val j.val = true := by
  decide +kernel

private theorem project_lt {v : ℕ} (h : v ∈ outside) : project v < 7 := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp projection_certificate v h)).1

def quotientLetter (x : ℕ) : Letter :=
  ofIndex ⟨project x % 7, Nat.mod_lt _ (by decide)⟩

private theorem reflects {x y : ℕ} (hx : x ∈ outside) (hy : y ∈ outside)
    (h : compatible (quotientLetter x) (quotientLetter y)) : hit x y = true := by
  apply projection_reflects _ _ hx hy
  have hc := (finite_compatibility
    ⟨project x % 7, Nat.mod_lt _ (by decide)⟩
    ⟨project y % 7, Nat.mod_lt _ (by decide)⟩).mp h
  simpa only [Nat.mod_eq_of_lt (project_lt hx), Nat.mod_eq_of_lt (project_lt hy)] using hc

private theorem compatible_refl (x : Letter) : compatible x x := by
  cases x <;> simp [compatible]

def compressWord {s : ℕ} (x : Fin s → ℕ) : Fin s → Letter := fun i => quotientLetter (x i)

/-- Finite bound for actual Paley outsider words. Two distinct words must have
one pair of letters lying in disjoint sets of old-edge witnesses. -/
theorem actual_code_card {s : ℕ} (W : Finset (Fin s → ℕ))
    (valid : ∀ x∈W, ∀ i, x i ∈ outside)
    (separate : ∀ x∈W, ∀ y∈W, x≠y → ∃ i, hit (x i) (y i) = false) :
    (W.card : ℝ) ≤ (2 + Real.sqrt 5)^s := by
  classical
  have inj : Set.InjOn compressWord (W : Set (Fin s → ℕ)) := by
    intro x hx y hy h
    by_contra hn
    obtain ⟨i, bad⟩ := separate x hx y hy hn
    have eq : quotientLetter (x i) = quotientLetter (y i) := congrFun h i
    have hh := reflects (valid x hx i) (valid y hy i)
      (show compatible (quotientLetter (x i)) (quotientLetter (y i)) by
        rw [eq]; exact compatible_refl _)
    simp [bad] at hh
  have hs : separated (W.image compressWord) := by
    intro a ha b hb hne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨i,hi⟩ := separate x hx y hy (fun h => hne (congrArg compressWord h))
    refine ⟨i, ?_⟩
    intro h
    have hh := reflects (valid x hx i) (valid y hy i) h
    simp [hi] at hh
  simpa only [Finset.card_image_of_injOn inj] using separated_card (W.image compressWord) hs

end Erdos77PaleyLovasz

#print axioms Erdos77PaleyLovasz.actual_code_card
