prelude
import Init.Core
import Init.Data.List.Range
import Init.Data.List.Basic
import Init.Data.Nat.Lemmas
import Init.Omega

namespace FleetHelpers.OneTypeFifteen

def fromA (a b : Nat) : Prop := a ≠ b
def fromB (b a : Nat) : Prop := b = a

def alternating (a b c d : Nat) : Prop :=
  fromA a b ∧ fromB b c ∧ fromA c d ∧ fromB d a

def chosen (b a d : Nat) : Prop := b=a ∧ b<d

theorem chosen_is_path {b a d : Nat} (h : chosen b a d) : fromB b a ∧ fromA a d := by
  have he : b=a := h.1
  have hl : b<d := h.2
  exact ⟨he, by unfold fromA; omega⟩

theorem covers_every_square (a c b d : Nat) (ordered : b<d)
    (square : alternating a b c d ∨ alternating a d c b) :
    chosen b a d ∨ chosen b c d := by
  cases square with
  | inl h => exact Or.inr ⟨h.2.1,ordered⟩
  | inr h => exact Or.inl ⟨h.2.2.2,ordered⟩

def tally (f : Nat → Nat) : Nat := ((List.range 15).map f).foldl Nat.add 0
def weightA (i : Nat) : Nat := 59+2*i
def weightB (_i : Nat) : Nat := 6
def outA (i : Nat) : Nat := tally (fun j => if i=j then 0 else weightB j)
def outB (j : Nat) : Nat := tally (fun i => if i=j then weightA i else 0)

def variance : Nat :=
  tally (fun i => weightA i*(90-outA i)^2)+tally (fun j => weightB j*(90-outB j)^2)

def markedMass : Nat :=
  tally (fun b => tally (fun d => if b<d then weightB b*weightA b*weightB d else 0))

def markedCount : Nat := tally (fun b => tally (fun d => if b<d then 1 else 0))

theorem weighted_totals : tally weightA=1095 ∧ tally weightB=90 ∧
    variance=72150 ∧ markedMass=255780 ∧ markedCount=105 := by decide +kernel

theorem two_fails : 3*variance+2*markedMass < 90^3 := by
  have h := weighted_totals
  rw [h.2.2.1,h.2.2.2.1]
  decide

theorem normalized_ratio : (3*variance+2*markedMass)*8100 = 8089*90^3 := by
  have h := weighted_totals
  rw [h.2.2.1,h.2.2.2.1]
  decide

end FleetHelpers.OneTypeFifteen
