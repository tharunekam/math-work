prelude
import BinaryAntipodalEnergy
import BinaryTriplePatterns

namespace Erdos77Antipodal
open Erdos77Binary Erdos77BinarySwitch

private theorem no_mass (n : Nat) (P : Cube n → Prop) (empty : ∀ x, ¬P x) :
    mass n P=0 := by
  induction n with
  | zero => exact if_neg (empty ())
  | succ n ih =>
    change mass n (fun x => P (false,x))+mass n (fun x => P (true,x))=0
    rw [ih _ (fun x => empty (false,x)), ih _ (fun x => empty (true,x))]; rfl

/-- A monochromatic set of at least three vertices contains at most one sheet of each tail. -/
theorem unique_sheet_of_clique {n : Nat} (P : Cube (n+1) → Prop) (c : Bool)
    (hom : ∀ u v, P u → P v → u≠v → Edge n c u v) (sz : 3≤mass (n+1) P)
    (x : Cube n) : ¬(P (false,x) ∧ P (true,x)) := by
  rintro ⟨hf,ht⟩
  let u : Cube (n+1) := (false,x)
  let v : Cube (n+1) := (true,x)
  have dne : u≠v := fun h => Bool.noConfusion (congrArg Prod.fst h)
  have h1 := mass_delete_member _ P u hf
  have h2 := mass_delete_member _ (fun z => P z ∧ z≠u) v ⟨ht,Ne.symm dne⟩
  have h0 := no_mass _ (fun z => (P z ∧ z≠u) ∧ z≠v) (by
    intro z hz
    have a := hom u z hf hz.1.1 (Ne.symm hz.1.2)
    have b := hom v z ht hz.1.1 (Ne.symm hz.2)
    exact partners_incompatible dne rfl z (a.2.2.2.trans b.2.2.2.symm))
  omega

noncomputable def selectSheets {n : Nat} (P : Cube (n+1) → Prop) (x : Cube n) : Option Bool := by
  classical exact if P (false,x) then some false else if P (true,x) then some true else none

private theorem selected_member {n : Nat} (P : Cube (n+1) → Prop) {x : Cube n} {d : Bool}
    (sel : selectSheets P x=some d) : P (d,x) := by
  classical
  by_cases f : P (false,x) <;> by_cases t : P (true,x) <;> cases d <;> simp_all [selectSheets]

theorem chosen_size_of_clique {n : Nat} (P : Cube (n+1) → Prop)
    (one : ∀ x, ¬(P (false,x) ∧ P (true,x))) : chosenSize n (selectSheets P)=mass (n+1) P := by
  classical
  rw [chosenSize_eq_mass]
  let bit (p : Prop) := @ite Int p (Classical.propDecidable _) 1 0
  change total n (fun x => bit (selectSheets P x≠none)) =
    total n (fun x => bit (P (false,x)))+total n (fun x => bit (P (true,x)))
  rw [←sum_add]
  apply congrArg (total n)
  funext x
  by_cases f : P (false,x)
  · have t : ¬P (true,x) := fun h => one x ⟨f,h⟩
    simp [selectSheets,bit,f,t]
  · by_cases t : P (true,x) <;> simp [selectSheets,bit,f,t]

/-- Every monochromatic clique of size s≥3 in the actual punctured graph obeys
(s−2)²≤2^n. The vertex family is arbitrary and the statement covers either color. -/
theorem arbitrary_clique_bound {n : Nat} (P : Cube (n+1) → Prop) (c : Bool)
    (hom : ∀ u v, P u → P v → u≠v → Edge n c u v) (sz : 3≤mass (n+1) P) :
    (mass (n+1) P-2)*(mass (n+1) P-2)≤(2:Int)^n := by
  have same := chosen_size_of_clique P (unique_sheet_of_clique P c hom sz)
  have uniform : ∀ x y, x≠y → ∀ d e, selectSheets P x=some d →
      selectSheets P y=some e → Edge n c (d,x) (e,y) := by
    intro x y ne d e hd he
    exact hom _ _ (selected_member P hd) (selected_member P he) (fun eq => ne (congrArg Prod.snd eq))
  have bound := chosen_clique_bound n (selectSheets P) c uniform (by omega)
  rwa [same] at bound
end Erdos77Antipodal

#print axioms Erdos77Antipodal.unique_sheet_of_clique
#print axioms Erdos77Antipodal.chosen_size_of_clique
#print axioms Erdos77Antipodal.arbitrary_clique_bound
