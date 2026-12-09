import Mathlib
import PatternRestriction
import PaletteRefinement
import FiveSpokeEncoding

namespace Erdos132.SixCatalogueSupport

open Erdos132.PatternRestriction Erdos132.FiveSpokeEncoding
open Erdos132.PlanarGram

abbrev Model := Colouring 6 6
abbrev Frame := Fin 10 → Fin 7

def UsesAll (frame : Frame) (row : Row) : Prop :=
  ∀ colour : Fin 7, (∃ edge : Fin 10, frame edge = colour) ∨
    (∃ spoke : Fin 5, row spoke = colour)

instance (frame : Frame) (row : Row) : Decidable (UsesAll frame row) := by
  unfold UsesAll
  infer_instance

def FullCheck (frame : Frame) (mask : Nat) : Prop :=
  ∀ a b c d e : Fin 7, UsesAll frame ![a, b, c, d, e] →
    mask.testBit (encode ![a, b, c, d, e]).val = true

instance (frame : Frame) (mask : Nat) : Decidable (FullCheck frame mask) := by
  unfold FullCheck
  infer_instance

theorem full_admits (frame : Frame) (mask : Nat) (checked : FullCheck frame mask)
    (row : Row) (full : UsesAll frame row) :
    mask.testBit (encode row).val = true := by
  have row_eq : ![row 0, row 1, row 2, row 3, row 4] = row := by
    funext i
    fin_cases i <;> rfl
  have result := checked (row 0) (row 1) (row 2) (row 3) (row 4)
    (by simpa only [row_eq] using full)
  simpa only [row_eq] using result

def edgeLeft : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
def edgeRight : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

private theorem edge_distinct : ∀ edge : Fin 10,
    (edgeLeft edge).castSucc ≠ (edgeRight edge).castSucc := by decide +kernel

private theorem spoke_distinct (i : Fin 5) : i.castSucc ≠ (5 : Fin 6) := by
  intro equal
  have values := congrArg Fin.val equal
  have bound := i.isLt
  change i.val = 5 at values
  omega

def oldColour (model : Model) (sites : Equiv.Perm (Fin 6)) (edge : Fin 10) : Fin 6 :=
  label model (sites (edgeLeft edge).castSucc) (sites (edgeRight edge).castSucc)

def spokeColour (model : Model) (sites : Equiv.Perm (Fin 6)) (i : Fin 5) : Fin 6 :=
  label model (sites i.castSucc) (sites 5)

def Matches (frame : Frame) (model : Model) (sites : Equiv.Perm (Fin 6))
    (colours : Fin 6 ↪ Fin 7) : Prop :=
  ∀ edge, colours (oldColour model sites edge) = frame edge

def Rejects (frame : Frame) (model : Model) (sites : Equiv.Perm (Fin 6))
    (first second : Fin 10) : Prop :=
  (oldColour model sites first = oldColour model sites second ∧ frame first ≠ frame second) ∨
  (oldColour model sites first ≠ oldColour model sites second ∧ frame first = frame second)

instance (frame : Frame) (model : Model) (sites : Equiv.Perm (Fin 6))
    (first second : Fin 10) : Decidable (Rejects frame model sites first second) := by
  unfold Rejects
  infer_instance

theorem rejects_matches (frame : Frame) (model : Model) (sites : Equiv.Perm (Fin 6))
    (colours : Fin 6 ↪ Fin 7) (frame_matches : Matches frame model sites colours)
    (first second : Fin 10) (rejects : Rejects frame model sites first second) : False := by
  rcases rejects with same | different
  · exact same.2 ((frame_matches first).symm.trans
      ((congrArg colours same.1).trans (frame_matches second)))
  · exact different.1 (colours.injective
      ((frame_matches first).trans (different.2.trans (frame_matches second).symm)))

structure Completion where
  bindings : Fin 6 → Fin 12
  freeColours : Fin 2 → Fin 6

def bindingSource (model : Model) (sites : Equiv.Perm (Fin 6))
    (completion : Completion) (colour : Fin 6) : Fin 6 :=
  if bound : (completion.bindings colour).val < 10 then
    oldColour model sites ⟨(completion.bindings colour).val, bound⟩
  else
    completion.freeColours ⟨(completion.bindings colour).val - 10, by
      have limit := (completion.bindings colour).isLt
      omega⟩

def template (frame : Frame) (freeValues : Fin 2 → Fin 7)
    (completion : Completion) (colour : Fin 6) : Fin 7 :=
  if bound : (completion.bindings colour).val < 10 then
    frame ⟨(completion.bindings colour).val, bound⟩
  else
    freeValues ⟨(completion.bindings colour).val - 10, by
      have limit := (completion.bindings colour).isLt
      omega⟩

def BindingValid (model : Model) (sites : Equiv.Perm (Fin 6))
    (completion : Completion) : Prop :=
  ∀ colour, bindingSource model sites completion colour = colour

instance (model : Model) (sites : Equiv.Perm (Fin 6)) (completion : Completion) :
    Decidable (BindingValid model sites completion) := by
  unfold BindingValid
  infer_instance

theorem template_eq (frame : Frame) (model : Model) (sites : Equiv.Perm (Fin 6))
    (completion : Completion) (valid : BindingValid model sites completion)
    (colours : Fin 6 ↪ Fin 7) (frame_matches : Matches frame model sites colours) :
    template frame (fun i => colours (completion.freeColours i)) completion = colours := by
  funext colour
  by_cases bound : (completion.bindings colour).val < 10
  · let edge : Fin 10 := ⟨(completion.bindings colour).val, bound⟩
    have source : oldColour model sites edge = colour := by
      simpa only [bindingSource, dif_pos bound] using valid colour
    simpa only [template, dif_pos bound] using
      (frame_matches edge).symm.trans (congrArg colours source)
  · let free : Fin 2 := ⟨(completion.bindings colour).val - 10, by
      have limit := (completion.bindings colour).isLt
      omega⟩
    have source : completion.freeColours free = colour := by
      simpa only [bindingSource, dif_neg bound] using valid colour
    simpa only [template, dif_neg bound] using congrArg colours source

def Covers (frame : Frame) (mask : Nat) (model : Model) (sites : Equiv.Perm (Fin 6))
    (completion : Completion) : Prop :=
  ∀ first second : Fin 7,
    Function.Injective (template frame ![first, second] completion) →
      mask.testBit (encode (fun i =>
        template frame ![first, second] completion (spokeColour model sites i))).val = true

instance (frame : Frame) (mask : Nat) (model : Model) (sites : Equiv.Perm (Fin 6))
    (completion : Completion) : Decidable (Covers frame mask model sites completion) := by
  unfold Covers
  infer_instance

theorem completion_admits (frame : Frame) (mask : Nat) (model : Model)
    (sites : Equiv.Perm (Fin 6)) (completion : Completion)
    (valid : BindingValid model sites completion)
    (covers : Covers frame mask model sites completion)
    (colours : Fin 6 ↪ Fin 7) (frame_matches : Matches frame model sites colours) :
    mask.testBit (encode (fun i => colours (spokeColour model sites i))).val = true := by
  let freeValues : Fin 2 → Fin 7 :=
    ![colours (completion.freeColours 0), colours (completion.freeColours 1)]
  have freeValues_eq : freeValues = fun i => colours (completion.freeColours i) := by
    funext i
    fin_cases i <;> rfl
  have colour_eq : template frame freeValues completion = colours := by
    rw [freeValues_eq]
    exact template_eq frame model sites completion valid colours frame_matches
  have injective : Function.Injective (template frame freeValues completion) := by
    rw [colour_eq]
    exact colours.injective
  have result := covers (colours (completion.freeColours 0))
    (colours (completion.freeColours 1)) injective
  change mask.testBit (encode (fun i =>
    template frame freeValues completion (spokeColour model sites i))).val = true at result
  simpa only [colour_eq] using result

def oldWitness (model : Model) (sites : Equiv.Perm (Fin 6)) (colour : Fin 6) :
    Option (Fin 10) :=
  (List.finRange 10).find? (fun edge => decide (oldColour model sites edge = colour))

def missingColours (model : Model) (sites : Equiv.Perm (Fin 6)) : List (Fin 6) :=
  (List.finRange 6).filter (fun colour => (oldWitness model sites colour).isNone)

def completionOf (model : Model) (sites : Equiv.Perm (Fin 6)) : Completion :=
  let missing := missingColours model sites
  { bindings := fun colour =>
      match oldWitness model sites colour with
      | some edge => ⟨edge.val, by have bound := edge.isLt; omega⟩
      | none => if colour = missing.getD 0 0 then 10 else 11
    freeColours := fun i => missing.getD i.val 0 }

def Check (frame : Frame) (mask : Nat) (model : Model) (sites : Equiv.Perm (Fin 6))
    (certificate : Nat) : Prop :=
  if certificate < 100 then
    Rejects frame model sites
      ⟨certificate / 10 % 10, Nat.mod_lt _ (by decide)⟩
      ⟨certificate % 10, Nat.mod_lt _ (by decide)⟩
  else
    BindingValid model sites (completionOf model sites) ∧
      Covers frame mask model sites (completionOf model sites)

instance (frame : Frame) (mask : Nat) (model : Model) (sites : Equiv.Perm (Fin 6))
    (certificate : Nat) : Decidable (Check frame mask model sites certificate) := by
  unfold Check
  infer_instance

theorem check_admits (frame : Frame) (mask : Nat) (model : Model)
    (sites : Equiv.Perm (Fin 6)) (certificate : Nat)
    (checked : Check frame mask model sites certificate)
    (colours : Fin 6 ↪ Fin 7) (frame_matches : Matches frame model sites colours) :
    mask.testBit (encode (fun i => colours (spokeColour model sites i))).val = true := by
  unfold Check at checked
  split_ifs at checked with rejected
  · exact (rejects_matches frame model sites colours frame_matches _ _ checked).elim
  · exact completion_admits frame mask model sites (completionOf model sites)
      checked.1 checked.2 colours frame_matches

def permutation (a : Fin 6) (b : Fin 5) (c : Fin 4) (d : Fin 3) (e : Fin 2) :
    Equiv.Perm (Fin 6) :=
  Equiv.Perm.decomposeFin.symm (a,
    Equiv.Perm.decomposeFin.symm (b,
      Equiv.Perm.decomposeFin.symm (c,
        Equiv.Perm.decomposeFin.symm (d,
          Equiv.Perm.decomposeFin.symm (e, Equiv.refl (Fin 1))))))

theorem permutation_covers (sites : Equiv.Perm (Fin 6)) :
    ∃ a b c d e, sites = permutation a b c d e := by
  obtain ⟨⟨a, rest5⟩, rfl⟩ := (Equiv.Perm.decomposeFin (n := 5)).symm.surjective sites
  obtain ⟨⟨b, rest4⟩, rfl⟩ := (Equiv.Perm.decomposeFin (n := 4)).symm.surjective rest5
  obtain ⟨⟨c, rest3⟩, rfl⟩ := (Equiv.Perm.decomposeFin (n := 3)).symm.surjective rest4
  obtain ⟨⟨d, rest2⟩, rfl⟩ := (Equiv.Perm.decomposeFin (n := 2)).symm.surjective rest3
  obtain ⟨⟨e, rest1⟩, rfl⟩ := (Equiv.Perm.decomposeFin (n := 1)).symm.surjective rest2
  have unit : rest1 = Equiv.refl (Fin 1) := by
    ext i
    exact Subsingleton.elim _ _
  subst rest1
  exact ⟨a, b, c, d, e, rfl⟩

/-- Every color-injective realization of a checked model has an allowed five-spoke row. -/
theorem admits_embedding (frame : Frame) (mask : Nat) (model : Model)
    (target : Colouring 6 7)
    (certificates : Fin 6 → Fin 5 → Fin 4 → Fin 3 → Fin 2 → Nat)
    (checked : ∀ a b c d e,
      Check frame mask model (permutation a b c d e) (certificates a b c d e))
    (embedding : Embedding model target)
    (old_edges : ∀ edge,
      label target (edgeLeft edge).castSucc (edgeRight edge).castSucc = frame edge) :
    mask.testBit (encode (fun i => label target i.castSucc 5)).val = true := by
  obtain ⟨sites, reindexed⟩ := PaletteRefinement.reindex embedding
  obtain ⟨a, b, c, d, e, equal⟩ := permutation_covers sites
  have frame_matches : Matches frame model sites embedding.colour := by
    intro edge
    exact (reindexed _ _ (edge_distinct edge)).symm.trans (old_edges edge)
  have verified : Check frame mask model sites (certificates a b c d e) := by
    rw [equal]
    exact checked a b c d e
  have result := check_admits frame mask model sites _ verified embedding.colour frame_matches
  have spokes : (fun i : Fin 5 => label target i.castSucc 5) =
      (fun i => embedding.colour (spokeColour model sites i)) := by
    funext i
    exact reindexed _ _ (spoke_distinct i)
  simpa only [spokes] using result

/-- A local six-color encoding can be placed in the shared seven-color palette. -/
theorem admits_refinement (frame : Frame) (mask : Nat) (model : Model)
    (localColouring : Colouring 6 6) (target : Colouring 6 7)
    (certificates : Fin 6 → Fin 5 → Fin 4 → Fin 3 → Fin 2 → Nat)
    (checked : ∀ a b c d e,
      Check frame mask model (permutation a b c d e) (certificates a b c d e))
    (classified : Embedding model localColouring)
    (p : Fin 6 → Plane) (x : Fin 6 → ℝ) (y : Fin 7 → ℝ)
    (x_injective : Function.Injective x) (y_injective : Function.Injective y)
    (local_measured : ∀ i j, i < j → sqDist (p i) (p j) = x (localColouring i j))
    (target_measured : ∀ i j, i < j → sqDist (p i) (p j) = y (target i j))
    (old_edges : ∀ edge,
      label target (edgeLeft edge).castSucc (edgeRight edge).castSucc = frame edge) :
    mask.testBit (encode (fun i => label target i.castSucc 5)).val = true := by
  obtain ⟨embedding, _⟩ := PaletteRefinement.exists_embedding localColouring target (by decide)
    p x y x_injective y_injective local_measured target_measured
  exact admits_embedding frame mask model target certificates checked
    (embedding.comp classified) old_edges

end Erdos132.SixCatalogueSupport

#print axioms Erdos132.SixCatalogueSupport.full_admits
#print axioms Erdos132.SixCatalogueSupport.rejects_matches
#print axioms Erdos132.SixCatalogueSupport.template_eq
#print axioms Erdos132.SixCatalogueSupport.completion_admits
#print axioms Erdos132.SixCatalogueSupport.check_admits
#print axioms Erdos132.SixCatalogueSupport.permutation_covers
#print axioms Erdos132.SixCatalogueSupport.admits_embedding
#print axioms Erdos132.SixCatalogueSupport.admits_refinement
