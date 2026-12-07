prelude
import TraceBounds

namespace Rule30TemporalFiber
open Rule30TraceBounds (advance value)

def capacity : Array Nat := #[0,124,71,217,71,133,141,256,93,177,124,256,256,256,256,256,93,124,217,217,93,164,256,256,177,177,256,256,256,256,256,256,71,217,71,217,141,256,141,256,93,256,124,256,256,256,256,256,217,217,217,217,256,256,256,256,256,256,256,256,256,256,256,256,71,133,141,256,71,133,141,256,124,217,256,256,256,256,256,256,93,164,256,256,93,164,256,256,217,217,256,256,256,256,256,256,141,256,141,256,141,256,141,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,93,177,124,217,124,256,164,256,93,177,124,256,256,256,256,256,177,177,217,217,256,256,256,256,177,177,256,256,256,256,256,256,93,217,124,217,164,256,164,256,93,256,124,256,256,256,256,256,217,217,217,217,256,256,256,256,256,256,256,256,256,256,256,256,124,217,164,256,124,256,164,256,124,217,256,256,256,256,256,256,217,217,256,256,256,256,256,256,217,217,256,256,256,256,256,256,164,256,164,256,164,256,164,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256]

/-- Count effective words over a prescribed sequence of center colors in
the controlled three-column language. -/
def fibers : List Bool → Nat → Nat
  | [], S => if S=0 then 0 else 1
  | b::rest, S => if b then fibers rest (advance S 2)
    else fibers rest (advance S 0) + fibers rest (advance S 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finite_weights : ∀ S : Fin 256,
    (if S.val=0 then 0 else 1) ≤ value capacity S.val ∧
    3*(value capacity (advance S.val 0)+value capacity (advance S.val 1)) ≤
      4*value capacity S.val ∧
    3*value capacity (advance S.val 2) ≤ 4*value capacity S.val := by decide

/-- Every individual center word has at most a fixed multiple of (4/3)^n
effective paths in this language, without any randomness hypothesis. -/
theorem prescribed_word (colors : List Bool) (S : Nat) (hS : S<256) :
    3^colors.length * fibers colors S ≤ 4^colors.length * value capacity S := by
  induction colors generalizing S with
  | nil => simpa only [List.length_nil, Nat.pow_zero, Nat.one_mul, fibers]
      using (finite_weights ⟨S,hS⟩).1
  | cons b rest ih =>
    have bounds := (Rule30TraceBounds.finite_bounds ⟨S,hS⟩).1
    have w := (finite_weights ⟨S,hS⟩).2
    cases b with
    | false =>
      have a := ih (advance S 0) bounds.1
      have b := ih (advance S 1) bounds.2.1
      change 3^(rest.length+1)*(fibers rest (advance S 0)+fibers rest (advance S 1)) ≤ _
      calc
        _ = 3*(3^rest.length*fibers rest (advance S 0)+3^rest.length*fibers rest (advance S 1)) := by
          simp only [Nat.pow_succ, Nat.mul_add]
          ac_rfl
        _ ≤ 3*(4^rest.length*value capacity (advance S 0)+4^rest.length*value capacity (advance S 1)) :=
          Nat.mul_le_mul_left 3 (Nat.add_le_add a b)
        _ = 4^rest.length*(3*(value capacity (advance S 0)+value capacity (advance S 1))) := by
          simp only [Nat.mul_add]
          ac_rfl
        _ ≤ 4^rest.length*(4*value capacity S) := Nat.mul_le_mul_left _ w.1
        _ = _ := by simp only [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
    | true =>
      have a := ih (advance S 2) bounds.2.2
      change 3^(rest.length+1)*fibers rest (advance S 2) ≤ _
      calc
        _ = 3*(3^rest.length*fibers rest (advance S 2)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 3*(4^rest.length*value capacity (advance S 2)) := Nat.mul_le_mul_left 3 a
        _ = 4^rest.length*(3*value capacity (advance S 2)) := by ac_rfl
        _ ≤ 4^rest.length*(4*value capacity S) := Nat.mul_le_mul_left _ w.2
        _ = _ := by simp only [List.length_cons, Nat.pow_succ, Nat.mul_assoc]

theorem full_initial (colors : List Bool) :
    3^colors.length * fibers colors 255 ≤ 4^colors.length * 256 := by
  change 3^colors.length * fibers colors 255 ≤ 4^colors.length * value capacity 255
  exact prescribed_word colors 255 (by decide)

end Rule30TemporalFiber
#print axioms Rule30TemporalFiber.finite_weights
#print axioms Rule30TemporalFiber.prescribed_word
#print axioms Rule30TemporalFiber.full_initial
