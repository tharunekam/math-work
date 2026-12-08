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
  decide (relabel c g (inverseSite c g i).val = i.val ∧
    edge c (inverseSite c g i).val (inverseSite c g j).val = edge c i.val j.val)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem hex_actions : ∀ g : Fin 12, ∀ i j : Fin 7, actionTest .hex g.val i j = true := by
  decide +kernel

private theorem hept_actions : ∀ g : Fin 14, ∀ i j : Fin 7, actionTest .hept g.val i j = true := by
  decide +kernel

theorem inverse_geometry (c : Shape) (g : Nat) (hg : g < (actions c).size) (i j : Fin 7) :
    relabel c g (inverseSite c g i).val = i.val ∧
      edge c (inverseSite c g i).val (inverseSite c g j).val = edge c i.val j.val := by
  cases c with
  | hex => exact of_decide_eq_true (hex_actions ⟨g,hg⟩ i j)
  | hept => exact of_decide_eq_true (hept_actions ⟨g,hg⟩ i j)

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
