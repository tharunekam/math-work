prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Data.List.Lemmas

/-! Three-adic parity after the unique contribution to 3 from 5+1. -/
namespace E1052Count

private def unitProduct : List Nat → Nat
  | [] => 1
  | x::xs => x*unitProduct xs
private def enlarged : List Nat → Nat
  | [] => 1
  | x::xs => (x+1)*enlarged xs

private theorem two_even_mod (a : Nat) : 2^(2*a) % 3 = 1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

private theorem count_mod (xs : List Nat) (ok : ∀ x ∈ xs, x%3 = 1) :
    unitProduct xs % 3 = 1 ∧ enlarged xs % 3 = 2^xs.length % 3 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨base,up⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem x hy))
    have r := ok x (List.mem_cons_self ..)
    have succ : (x+1)%3 = 2 := by omega
    constructor
    · change (x*unitProduct xs)%3 = 1
      rw [Nat.mul_mod,r,base]
    · change ((x+1)*enlarged xs)%3 = 2^(xs.length+1)%3
      rw [Nat.mul_mod,succ,up,Nat.pow_succ,Nat.mul_mod (2^xs.length)]
      rw [Nat.mul_comm]

theorem outside_count_even (a : Nat) (evenA : a%2 = 0) (xs : List Nat)
    (valid : ∀ x ∈ xs, x%3 = 1)
    (unitary : 4*(2^a+1)*enlarged xs = 5*2^a*unitProduct xs) :
    xs.length % 2 = 0 := by
  obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero evenA
  have amod : 2^a%3 = 1 := by rw [hb,two_even_mod]
  obtain ⟨base,up⟩ := count_mod xs valid
  have eq := congrArg (fun x : Nat => x%3) unitary
  change (4*(2^a+1)*enlarged xs)%3 = (5*2^a*unitProduct xs)%3 at eq
  rw [Nat.mul_mod _ (enlarged xs),Nat.mul_mod _ (unitProduct xs),
    Nat.mul_mod 4,Nat.mul_mod 5,Nat.add_mod,amod,base,up] at eq
  change (2*(2^xs.length%3))%3 = 2 at eq
  have small := Nat.mod_lt (2^xs.length) (by decide : 0 < 3)
  have par : 2^xs.length % 3 = 1 := by omega
  by_cases he : xs.length%2=0
  · exact he
  · have hl : xs.length = 2*(xs.length/2)+1 := by omega
    rw [hl,Nat.pow_succ,Nat.mul_mod,two_even_mod] at par
    contradiction

#print axioms outside_count_even
end E1052Count
