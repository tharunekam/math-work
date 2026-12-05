import AlignedPerm
import RowMajorTableau
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Prod

namespace TableauFleet

open OMA.S_mo_270482

private def includeCells {s R : Finset Cell} (hs : s ⊆ R) :
    ↥s ≃ {x : ↥R // x.val ∈ s} where
  toFun c := ⟨⟨c.val, hs c.property⟩, c.property⟩
  invFun c := ⟨c.val.val, c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def excludeCells (R s : Finset Cell) :
    ↥(R \ s) ≃ {x : ↥R // x.val ∉ s} where
  toFun c := ⟨⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩, (Finset.mem_sdiff.mp c.property).2⟩
  invFun c := ⟨c.val.val, Finset.mem_sdiff.mpr ⟨c.val.property, c.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def imageChoice {R s : Finset Cell} (hs : s ⊆ R) (e : Equiv.Perm ↥R) :
    ↥(R.powersetCard s.card) := by
  classical
  let f : ↥s → Cell := fun x => (e ⟨x.val, hs x.property⟩).val
  have fi : Function.Injective f := by
    intro a b h
    have same : (⟨a.val, hs a.property⟩ : ↥R) = ⟨b.val, hs b.property⟩ :=
      e.injective (Subtype.ext h)
    exact Subtype.ext (congrArg (fun c : ↥R => c.val) same)
  refine ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
  · intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact (e ⟨x.val, hs x.property⟩).property
  · rw [Finset.card_image_of_injective _ fi, Finset.card_univ, Fintype.card_coe]

private theorem imageChoice_mem {R s : Finset Cell} (hs : s ⊆ R)
    (e : Equiv.Perm ↥R) (x : ↥R) :
    (e x).val ∈ (imageChoice hs e).val ↔ x.val ∈ s := by
  classical
  change (e x).val ∈ Finset.univ.image (fun a : ↥s => (e ⟨a.val, hs a.property⟩).val) ↔ _
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
    have eq : (⟨a.val, hs a.property⟩ : ↥R) = x := e.injective (Subtype.ext ha)
    exact eq ▸ a.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨x.val,h⟩, Finset.mem_univ _, rfl⟩

private theorem imageChoice_eq_iff {R s : Finset Cell} (hs : s ⊆ R)
    (e : Equiv.Perm ↥R) (b : ↥(R.powersetCard s.card)) :
    imageChoice hs e = b ↔ ∀ x : ↥R, x.val ∈ s ↔ (e x).val ∈ b.val := by
  constructor
  · intro h x
    rw [← h]
    exact (imageChoice_mem hs e x).symm
  · intro h
    apply Subtype.ext
    ext c
    by_cases hc : c ∈ R
    · let y : ↥R := ⟨c,hc⟩
      have equivalence := (imageChoice_mem hs e (e.symm y)).trans (h (e.symm y))
      simpa [y] using equivalence
    · exact iff_of_false
        (fun h1 => hc ((Finset.mem_powersetCard.mp (imageChoice hs e).property).1 h1))
        (fun h2 => hc ((Finset.mem_powersetCard.mp b.property).1 h2))

private noncomputable def labelFiber {R s : Finset Cell} (hs : s ⊆ R)
    (b : ↥(R.powersetCard s.card)) :
    {e : Equiv.Perm ↥R // imageChoice hs e = b} ≃ Labeling s × Labeling (R \ s) := by
  classical
  obtain ⟨hb, card⟩ := Finset.mem_powersetCard.mp b.property
  have comp : (R \ b.val).card = (R \ s).card := by
    rw [Finset.card_sdiff_of_subset hb, Finset.card_sdiff_of_subset hs, card]
  let first : {x : ↥R // x.val ∈ b.val} ≃ Fin s.card :=
    (includeCells hb).symm.trans ((rowMajorTableau b.val).val.trans (finCongr card))
  let second : {x : ↥R // x.val ∉ b.val} ≃ Fin (R \ s).card :=
    (excludeCells R b.val).symm.trans ((rowMajorTableau (R \ b.val)).val.trans (finCongr comp))
  exact (Equiv.subtypeEquivRight (fun e => imageChoice_eq_iff hs e b)).trans
    ((alignedPermEquiv (fun x : ↥R => x.val ∈ s) (fun x => x.val ∈ b.val)).trans
      ((Equiv.equivCongr (includeCells hs).symm first).prodCongr
       (Equiv.equivCongr (excludeCells R s).symm second)))

/-- The first component records precisely where the labels assigned to `s`
lie in the fixed row-major enumeration of `R`. The other two components
retain the relative label orders on `s` and its complement. -/
noncomputable def splitLabeling (R s : Finset Cell) (hs : s ⊆ R) :
    Labeling R ≃ ↥(R.powersetCard s.card) × Labeling s × Labeling (R \ s) := by
  let reorder : Labeling R ≃ Equiv.Perm ↥R :=
    Equiv.equivCongr (Equiv.refl ↥R) (rowMajorTableau R).val.symm
  exact reorder.trans ((Equiv.sigmaFiberEquiv (imageChoice hs)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (labelFiber hs)))

end TableauFleet
