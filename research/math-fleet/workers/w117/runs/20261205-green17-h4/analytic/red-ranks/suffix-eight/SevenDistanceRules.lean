import Mathlib.Tactic

/-! A sound finite check for the distances which can be represented by a pair of earlier red positions. -/
namespace Green17SevenDistances

def clear (x : Nat) : List Nat → Finset Nat → Finset Nat
  | [], missing => missing
  | a::tail, missing => clear x tail (missing.erase (x-2*a))

def finish (old : List Nat) (missing : Finset Nat) : List Nat → Finset Nat
  | [] => missing
  | x::tail => finish (x::old) (clear x old missing) tail

def capacity (known : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => known+capacity (known+1) r

theorem clear_bound (x : Nat) (old : List Nat) (missing : Finset Nat) :
    missing.card ≤ (clear x old missing).card+old.length := by
  induction old generalizing missing with
  | nil => simp [clear]
  | cons a tail ih =>
    have h := ih (missing.erase (x-2*a))
    have e : missing.card ≤ (missing.erase (x-2*a)).card+1 := by
      rw [Finset.card_erase_eq_ite]
      split <;> omega
    simp only [clear,List.length_cons]
    omega

theorem finish_bound (old xs : List Nat) (missing : Finset Nat) :
    missing.card ≤ (finish old missing xs).card+capacity old.length xs.length := by
  induction xs generalizing old missing with
  | nil => simp [finish,capacity]
  | cons x tail ih =>
    have a := clear_bound x old missing
    have b := ih (x::old) (clear x old missing)
    simp only [finish,List.length_cons,capacity] at b ⊢
    omega

def ordered : Nat → List Nat → Prop
  | _, [] => True
  | start, x::rest => start≤x ∧ x<52 ∧ ordered (x+1) rest

def test (start : Nat) (old : List Nat) (missing : Finset Nat) : Nat → Bool
  | 0 => decide (0<missing.card)
  | r+1 =>
    if capacity old.length (r+1)<missing.card then true else
    (List.range (52-start)).all (fun j =>
      let x := start+j
      test (x+1) (x::old) (clear x old missing) r)

theorem sound (xs : List Nat) (start : Nat) (old : List Nat) (missing : Finset Nat)
    (order : ordered start xs) (checked : test start old missing xs.length=true) :
    0<(finish old missing xs).card := by
  induction xs generalizing start old missing with
  | nil => exact of_decide_eq_true checked
  | cons x tail ih =>
    obtain ⟨low,hi,rest⟩ := order
    simp only [List.length_cons,test] at checked
    split at checked
    next budget =>
      have h := finish_bound old (x::tail) missing
      simp only [List.length_cons] at h
      omega
    next =>
      have index : x-start ∈ List.range (52-start) := List.mem_range.mpr (by omega)
      have child := List.all_eq_true.mp checked (x-start) index
      rw [show start+(x-start)=x by omega] at child
      exact ih (x+1) (x::old) (clear x old missing) rest child

def target : Finset Nat := Finset.Icc 1 17

def first (a : Nat) := test (a+1) [a,0] (clear a [0] target) 5

#print axioms sound
end Green17SevenDistances
