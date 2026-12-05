import InvariantPlateauInteger
import Mathlib.Tactic.FinCases

namespace VegaPlateauInteger
open VegaC00Primitive (every both)
noncomputable section

private theorem every_member {n : Nat} {f : Nat → Bool} (h : every n f=true)
    (j : Nat) (hj : j<n) : f j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change both (every n f) (f n)=true at h
    have pair : every n f=true ∧ f n=true := by
      cases a : every n f <;> cases b : f n <;> simp [both,a,b] at h ⊢
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with low | same
    · exact ih pair.1 low
    · simpa only [same] using pair.2

inductive Span (p : Nat) : Nat → Nat → Prop where
  | segment (a n : Nat) (h : every n (fun j => checked p (a+j))=true) : Span p a (a+n)
  | join {a b c : Nat} (left : Span p a b) (right : Span p b c) : Span p a c

theorem Span.sound {p a b : Nat} (cover : Span p a b) :
    ∀ m, a≤m → m<b → checked p m=true := by
  induction cover with
  | segment a n ok =>
    intro m lo hi
    have h := every_member ok (m-a) (by omega)
    have back : a+(m-a)=m := by omega
    simpa only [back] using h
  | @join a b c left right leftSound rightSound =>
    intro m lo hi
    by_cases cut : m < b
    · exact leftSound m lo cut
    · exact rightSound m (Nat.le_of_not_gt cut) hi

end
end VegaPlateauInteger
