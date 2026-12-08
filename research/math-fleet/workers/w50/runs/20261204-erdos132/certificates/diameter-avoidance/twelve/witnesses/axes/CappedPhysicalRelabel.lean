module
prelude
public import CappedAxisWords

@[expose] public section
namespace Erdos132.CappedAxisWords
open CappedSparseRows (Shape Linear edge star)

def reverseAction : Shape → Array Nat
  | .hex => #[0,1,2,6,4,5,3,7,8,10,9,11]
  | .hept => #[0,1,2,4,3,5,6,12,8,11,10,9,7,13]

def inverseSite (c : Shape) (g : Nat) (i : Fin 7) : Fin 7 :=
  ⟨relabel c ((reverseAction c)[g]?.getD 0) i.val % 7,Nat.mod_lt _ (by decide)⟩

private def actionTest (c : Shape) (g : Nat) (i j : Fin 7) : Bool :=
  let u := edge c (inverseSite c g i).val (inverseSite c g j).val
  let v := edge c i.val j.val
  decide (relabel c g (inverseSite c g i).val = i.val ∧
    u.a = v.a ∧ u.b = v.b ∧ u.c = v.c ∧ u.d = v.d)

private theorem same_coefficients (u v : FourCoefficient.V)
    (h : u.a=v.a ∧ u.b=v.b ∧ u.c=v.c ∧ u.d=v.d) : u=v := by
  obtain ⟨ua,ub,uc,ud⟩ := u
  obtain ⟨va,vb,vc,vd⟩ := v
  change ua=va ∧ ub=vb ∧ uc=vc ∧ ud=vd at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem hex_actions : ∀ g : Fin 12, ∀ i j : Fin 7, actionTest .hex g.val i j = true := by
  unfold actionTest
  decide +kernel

private theorem hept_actions : ∀ g : Fin 14, ∀ i j : Fin 7, actionTest .hept g.val i j = true := by
  unfold actionTest
  decide +kernel

theorem inverse_geometry (c : Shape) (g : Nat) (hg : g < (actions c).size) (i j : Fin 7) :
    relabel c g (inverseSite c g i).val = i.val ∧
      edge c (inverseSite c g i).val (inverseSite c g j).val = edge c i.val j.val := by
  have checked : actionTest c g i j = true := by
    cases c with
    | hex => exact hex_actions ⟨g,hg⟩ i j
    | hept => exact hept_actions ⟨g,hg⟩ i j
  let u := edge c (inverseSite c g i).val (inverseSite c g j).val
  let v := edge c i.val j.val
  change decide (relabel c g (inverseSite c g i).val = i.val ∧
    u.a=v.a ∧ u.b=v.b ∧ u.c=v.c ∧ u.d=v.d) = true at checked
  have terms := of_decide_eq_true checked
  exact ⟨terms.1,same_coefficients u v terms.2⟩

private def spokeFromLabel (c : Shape) (k : Nat) : Linear :=
  match k with
  | 3 => CappedSparseRows.linX
  | 4 => CappedSparseRows.linY
  | q => CappedSparseRows.con (CappedSparseRows.old c q)

private theorem spoke_label (c : Shape) (w i : Nat) :
    star c w i = spokeFromLabel c (digit c w i) := by cases c <;> rfl

theorem spoke_eq_of_digit (c : Shape) (v w i j : Nat) (h : digit c v i = digit c w j) :
    star c v i = star c w j := by rw [spoke_label,spoke_label,h]

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.inverse_geometry
#print axioms Erdos132.CappedAxisWords.spoke_eq_of_digit
