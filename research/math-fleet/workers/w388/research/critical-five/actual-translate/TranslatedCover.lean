prelude
import Init.Omega
import Init.Data.Nat.Dvd
import Init.Data.List.Lemmas
import Init.ByCases

/-! A direct kernel certificate for divisors at the sites of a translated interval. -/
namespace W388TranslatedCover

def Hit (x n : Nat) : Prop :=
  ∃ d : Nat, 1 < d ∧ d ≤ x ∧ (d % 5 = 2 ∨ d % 5 = 3) ∧ d ∣ n

def Interval (x a len : Nat) : Prop := ∀ j < len, Hit x (a+j)

def check (x a : Nat) : List Nat → Bool
  | [] => true
  | p :: rest =>
    decide (1 < p ∧ p ≤ x ∧ (p%5 = 2 ∨ p%5 = 3) ∧ a%p = 0) &&
      check x (a+1) rest

theorem sound (x a : Nat) (w : List Nat) (h : check x a w = true) :
    Interval x a w.length := by
  induction w generalizing a with
  | nil =>
    intro j hj
    exact False.elim (Nat.not_lt_zero j hj)
  | cons p tl ih =>
    simp only [check, Bool.and_eq_true] at h
    have hp := of_decide_eq_true h.1
    intro j hj
    cases j with
    | zero =>
      exact ⟨p,hp.1,hp.2.1,hp.2.2.1,Nat.dvd_of_mod_eq_zero hp.2.2.2⟩
    | succ k =>
      have hk : k < tl.length := Nat.lt_of_succ_lt_succ hj
      have hit := ih (a+1) h.2 k hk
      have eq : (a+1)+k=a+(k+1) := by omega
      exact eq ▸ hit

theorem append {x a m n : Nat} (left : Interval x a m)
    (right : Interval x (a+m) n) : Interval x a (m+n) := by
  intro j hj
  by_cases h : j<m
  · exact left j h
  · have hj' : j-m<n := by omega
    have he : (a+m)+(j-m)=a+j := by omega
    exact he ▸ right (j-m) hj'

#print axioms sound
#print axioms append
end W388TranslatedCover

