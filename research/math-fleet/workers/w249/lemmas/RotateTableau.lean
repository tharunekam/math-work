import HookModel

namespace TableauFleet

open OMA.S_mo_270482

def rowBefore (a b : Cell) : Prop := a.1 = b.1 ∧ a.2 < b.2
def colBefore (a b : Cell) : Prop := a.2 = b.2 ∧ a.1 < b.1

theorem rotateCell_mem {m n : ℕ} {c : Cell} (hc : c ∈ rectangle m n) :
    rotateCell m n c ∈ rectangle m n := by
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hc
  apply Finset.mem_product.mpr
  rw [Finset.mem_range] at hi hj
  constructor <;> apply Finset.mem_range.mpr <;> dsimp [rotateCell] <;> omega

theorem rotateCell_invol {m n : ℕ} {c : Cell} (hc : c ∈ rectangle m n) :
    rotateCell m n (rotateCell m n c) = c := by
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hc
  rw [Finset.mem_range] at hi hj
  ext <;> dsimp [rotateCell] <;> omega

def rotateCellsEquiv (m n : ℕ) (s : Finset Cell) :
    ↥(rectangle m n \ s) ≃ ↥(rotComplement m n s) where
  toFun a := ⟨rotateCell m n a.val, Finset.mem_image_of_mem _ a.property⟩
  invFun b := ⟨rotateCell m n b.val, by
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.property
    rw [← hab, rotateCell_invol (Finset.mem_sdiff.mp ha).1]
    exact ha⟩
  left_inv a := Subtype.ext (rotateCell_invol (Finset.mem_sdiff.mp a.property).1)
  right_inv b := by
    apply Subtype.ext
    apply rotateCell_invol
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.property
    rw [← hab]
    exact rotateCell_mem (Finset.mem_sdiff.mp ha).1

def reverseLabels {a b : ℕ} (h : a = b) : Fin a ≃ Fin b := by
  subst b
  exact ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

theorem reverseLabels_lt {a b : ℕ} (h : a = b) (i j : Fin a) :
    reverseLabels h i < reverseLabels h j ↔ j < i := by
  subst b
  change i.rev < j.rev ↔ j < i
  simp

def rotateFilling (m n : ℕ) (s : Finset Cell) :
    Labeling (rectangle m n \ s) ≃ Labeling (rotComplement m n s) := by
  let e := rotateCellsEquiv m n s
  have h : (rectangle m n \ s).card = (rotComplement m n s).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  exact Equiv.equivCongr e (reverseLabels h)

end TableauFleet
