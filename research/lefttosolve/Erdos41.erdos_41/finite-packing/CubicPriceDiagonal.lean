module
prelude
public import CubicPriceFrequency

@[expose] public section
namespace Erdos41.CubicPriceFrequency

/-- Along one sequence of prefix lengths, the empirical price escapes
each fixed cubic ceiling at every prescribed reciprocal accuracy. -/
def DiagonalEscape : Prop :=
  ∀a : Nat → Nat,StrictRow a → ∃n : Nat → Nat,
    (∀t,n t<n (t+1)) ∧
    ∀C K t,C≤t → K≤t → K*count (good a C) (n t)≤n t

private theorem ceilings (a : Nat → Nat) (C D n : Nat) (le : C≤D) :
    count (good a C) n≤count (good a D) n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have wider : good a C n=true → good a D n=true := by
      intro fit
      apply decide_eq_true
      exact Nat.le_trans (of_decide_eq_true fit) (Nat.mul_le_mul_right _ le)
    cases small : good a C n <;> cases big : good a D n <;>
      simp [count,small,big] at * <;> omega

theorem diagonal_iff : NoCubicBound ↔ DiagonalEscape := by
  rw [equivalence]
  constructor
  · intro full a row
    let pick (t m : Nat) := Classical.choose (full a row t t m)
    have spec (t m : Nat) : m≤pick t m ∧ 0<pick t m ∧
        t*count (good a t) (pick t m)≤pick t m := Classical.choose_spec (full a row t t m)
    let ls : Nat → Nat := Nat.rec (pick 0 1) (fun t last => pick (t+1) (last+1))
    have rise (t : Nat) : ls t<ls (t+1) := (spec (t+1) (ls t+1)).1
    have diagonal (t : Nat) : t*count (good a t) (ls t)≤ls t := by
      cases t with
      | zero => exact (spec 0 1).2.2
      | succ t => exact (spec (t+1) (ls t+1)).2.2
    refine ⟨ls,rise,?_⟩
    intro C K t ct kt
    exact Nat.le_trans (Nat.mul_le_mul kt (ceilings a C t (ls t) ct)) (diagonal t)
  · intro diag a row C K N
    obtain ⟨ls,rise,thin⟩ := diag a row
    have late (t : Nat) : t≤ls t := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih => have h := rise t; omega
    let t := N+C+K+1
    have afterward := late t
    have lower : N<t := by unfold t; omega
    exact ⟨ls t,by omega,by omega,thin C K t (by unfold t; omega) (by unfold t; omega)⟩

end Erdos41.CubicPriceFrequency
#print axioms Erdos41.CubicPriceFrequency.diagonal_iff
