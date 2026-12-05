module
public import GapRectangle98
@[expose] public section
namespace A154258.EvenOddSignature
open GapRectangle98

private def State (a b : Nat) : Prop :=
  (a=0 ∧ b=1) ∨
  (a=1 ∧ b=1) ∨
  (a=1 ∧ b=2) ∨
  (a=2 ∧ b=3) ∨
  (a=3 ∧ b=5) ∨
  (a=5 ∧ b=0) ∨
  (a=0 ∧ b=5) ∨
  (a=5 ∧ b=5) ∨
  (a=5 ∧ b=2) ∨
  (a=2 ∧ b=7) ∨
  (a=7 ∧ b=1) ∨
  (a=1 ∧ b=0)
private instance (a b : Nat) : Decidable (State a b) := by unfold State; infer_instance

private theorem forward {a b : Nat} (h : State a b) : State b ((a+b)%8) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem state (n : Nat) : State ((pair n).1%8) ((pair n).2%8) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change State ((pair n).2%8) (((pair n).1+(pair n).2)%8)
    rw [Nat.add_mod]
    exact forward ih

private theorem even_residue (s : Nat) (he : (pair s).1%2=0) :
    (pair s).1%8=0 ∨ (pair s).1%8=2 := by
  have st := state s
  obtain ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ := st <;> omega

private theorem odd_square (x : Nat) (ho : x%2=1) : x^2%8=1 := by
  have cases : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
  rw [Nat.pow_two,Nat.mul_mod]
  rcases cases with h|h|h|h <;> rw [h] <;> decide

/-- A shift with even linear Fibonacci term and odd squared Fibonacci term
uses only the residues one and three modulo eight. -/
theorem shift_residues (s t : Nat) (hs : (pair s).1%2=0) (ht : (pair t).1%2=1) :
    value s t%8=1 ∨ value s t%8=3 := by
  have a := even_residue s hs
  have b := odd_square _ ht
  unfold value
  rw [Nat.add_mod,b]
  rcases a with h|h <;> rw [h] <;> decide

theorem no_four_mod_eight (s t b u d : Nat) (hs : (pair s).1%2=0) (ht : (pair t).1%2=1)
    (hb : (pair b).1%2=0) (hu : (pair u).1%2=1) (hd : d%8=4) :
    value s t+d≠value b u := by
  have lo := shift_residues s t hs ht
  have hi := shift_residues b u hb hu
  omega

#print axioms shift_residues
#print axioms no_four_mod_eight
end A154258.EvenOddSignature
