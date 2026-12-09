prelude
import Support26407BCDEBeyondSecond
import Support26407FactorForms

namespace Support26407BCDEBeyondSingletonBox
open Force8191Euler Support26407PackingMass Support26407PackingLedger
open Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- The largest possible exceptional multiplier gives the upper endpoint
for a singleton ordinary remainder. -/
def scaledNum (p : Nat) := eulerNum (enlarged p) * ((exceptionalFloor+1)*(exceptionalFloor+1))
def scaledDen (p : Nat) := 2 * (enlarged p).prod * (exceptionalFloor*exceptionalFloor)
def upper (p : Nat) := scaledNum p / (scaledDen p - scaledNum p)

theorem exact_windows :
    (cutoff 92594535421 + 1, upper 92594535421) = (1496822541062,1496822783974) ∧
    (cutoff 137437872127 + 1, upper 137437872127) = (238558700787,238558706956) ∧
    (cutoff 225618225631 + 1, upper 225618225631) = (142134506269,142134508458) := by
  decide +kernel

/-- All squarefree subproducts of the unused ordinary anchors. -/
private def subproducts : List Nat → List Nat
  | [] => [1]
  | x::xs => let tail := subproducts xs; tail ++ tail.map (x * ·)

private theorem selected_mem (A : List Nat) (f : Nat → Bool) :
    (A.filter f).prod ∈ subproducts A := by
  induction A with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    by_cases hx : f x = true
    · simp only [List.filter_cons, hx, if_true, List.prod_cons, subproducts]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · have no : f x = false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, no, Bool.false_eq_true, if_false, subproducts]
      exact List.mem_append_left _ ih

private def check (p lo hi : Nat) : Bool :=
  (subproducts (Support26407ZeroSorted.fastAnchors (enlarged p))).all fun t =>
    decide (hi + 1 < t) || (List.range 42).all fun a =>
      (List.range 9).all fun b => decide (¬ (lo + 1 < 2^a * 41^b * t ∧ 2^a * 41^b * t ≤ hi + 1))

private theorem facts {p : Nat} (hp : p ∈ alternatives) :
    scaledNum p < scaledDen p ∧ upper p + 1 < 2^42 ∧ upper p + 1 < 41^9 ∧
    check p (cutoff p) (upper p) = true := by
  simp only [alternatives, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem scaled_lt {p : Nat} (hp : p ∈ alternatives) : scaledNum p < scaledDen p := (facts hp).1

/-- No filtered squarefree subproduct of the true unused anchors, multiplied
by arbitrary powers of 2 and 41, produces a successor in the singleton window. -/
theorem exclude_form {p q a b : Nat} (hp : p ∈ alternatives)
    (lo : cutoff p < q) (hi : q ≤ upper p)
    (form : q+1 = 2^a * 41^b *
      (Support26407FactorForms.selected (unusedAnchors (enlarged p)) (q+1)).prod) : False := by
  let t := (Support26407FactorForms.selected (unusedAnchors (enlarged p)) (q+1)).prod
  change q+1 = 2^a * 41^b * t at form
  have tp : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at form
    omega
  have ha : 0 < 2^a := Nat.pow_pos (by decide)
  have hb : 0 < 41^b := Nat.pow_pos (by decide)
  have an : 2^a ≤ q+1 := by
    rw [form]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ hb) (Nat.le_mul_of_pos_right _ tp)
  have bn : 41^b ≤ q+1 := by
    rw [form]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ ha) (Nat.le_mul_of_pos_right _ tp)
  have tn : t ≤ q+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
  have bound := facts hp
  have aSmall : a < 42 := by
    apply Classical.byContradiction
    intro no
    have powLe := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt no)
    omega
  have bSmall : b < 9 := by
    apply Classical.byContradiction
    intro no
    have powLe := Nat.pow_le_pow_right (n:=41) (by decide) (Nat.le_of_not_gt no)
    omega
  have member : t ∈ subproducts (Support26407ZeroSorted.fastAnchors (enlarged p)) := by
    rw [← Support26407ZeroSorted.agree]
    exact selected_mem _ _
  have step := List.all_eq_true.mp bound.2.2.2 t member
  rcases Bool.or_eq_true_iff.mp step with large | small
  · have := of_decide_eq_true large
    omega
  · have inner := List.all_eq_true.mp small a (List.mem_range.mpr aSmall)
    have no := of_decide_eq_true (List.all_eq_true.mp inner b (List.mem_range.mpr bSmall))
    apply no
    rw [← form]
    omega

#print axioms exact_windows
#print axioms scaled_lt
#print axioms exclude_form
end Support26407BCDEBeyondSingletonBox
