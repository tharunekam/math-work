prelude
import BinaryGraphCaps

namespace Erdos77Binary

private def signBit : Bool → Int | false => 1 | true => -1
private def character (n : Nat) (s : Bool) (u x : Cube n) : Int := signBit (s ^^ dot n u x)

private theorem vanish (n : Nat) (s : Bool) (u : Cube n) (h : u ≠ origin n) :
    total n (character n s u) = 0 := total_character n s u h

private theorem sum_add (n : Nat) (f g : Cube n → Int) :
    total n (fun x => f x+g x) = total n f+total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem sum_scale (n : Nat) (c : Int) (f : Cube n → Int) :
    total n (fun x => c*f x) = c * total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Int.mul_add]

theorem dot_xor (n : Nat) (u v x : Cube n) :
    dot n (add n u v) x = (dot n u x ^^ dot n v x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    rcases x with ⟨z,x⟩
    simp only [dot,add,ih]
    cases p <;> cases q <;> cases z <;> cases dot n u x <;> cases dot n v x <;> rfl

private theorem sum_nonzero (n : Nat) {u v : Cube n} (h : u ≠ v) : add n u v ≠ origin n := by
  induction n with
  | zero => exact (h (by cases u; cases v; rfl)).elim
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    intro hz
    have fst : (p ^^ q)=false := congrArg Prod.fst hz
    have snd : add n u v = origin n := congrArg Prod.snd hz
    have hp : p=q := by cases p <;> cases q <;> simp_all
    have hv : u=v := Classical.byContradiction (fun hn => ih hn snd)
    cases hp
    cases hv
    exact h rfl

private def tripleInd (a b c p q r : Bool) : Int :=
  if a=p ∧ b=q ∧ c=r then 1 else 0

/-- Three linearly independent masks have all eight joint-value classes of exact size 2^n/8. -/
theorem independent_triple_fiber (n : Nat) (u v w : Cube n)
    (hu : u ≠ origin n) (hv : v ≠ origin n) (hw : w ≠ origin n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hi : add n u v ≠ w) (a b c : Bool) :
    8*total n (fun x => tripleInd a b c (dot n u x) (dot n v x) (dot n w x)) = (2:Int)^n := by
  rw [←sum_scale]
  have pt (x : Cube n) : 8*tripleInd a b c (dot n u x) (dot n v x) (dot n w x) =
      1+character n a u x+character n b v x+character n c w x+
      character n (a ^^ b) (add n u v) x+character n (a ^^ c) (add n u w) x+
      character n (b ^^ c) (add n v w) x+character n ((a ^^ b) ^^ c) (add n (add n u v) w) x := by
    unfold character tripleInd
    simp only [dot_xor]
    cases a <;> cases b <;> cases c <;> cases dot n u x <;> cases dot n v x <;> cases dot n w x <;> rfl
  rw [funext pt]
  simp only [sum_add, total_one, vanish n a u hu, vanish n b v hv, vanish n c w hw,
    vanish n (a ^^ b) (add n u v) (sum_nonzero n huv),
    vanish n (a ^^ c) (add n u w) (sum_nonzero n huw),
    vanish n (b ^^ c) (add n v w) (sum_nonzero n hvw),
    vanish n ((a ^^ b) ^^ c) (add n (add n u v) w) (sum_nonzero n hi), Int.add_zero]

/-- Each ordered pair has only one possible third vertex at which any color pattern
can exceed the one-eighth bound in the real, loopless binary coloring. -/
theorem overloaded_triple_forces_sum (n : Nat) (u v w : Cube n)
    (hu : u ≠ origin n) (hv : v ≠ origin n) (hw : w ≠ origin n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (a b c : Bool)
    (bad : (2:Int)^n < 8*mass n (fun x => Edge n a u x ∧ Edge n b v x ∧ Edge n c w x)) :
    w = add n u v := by
  apply Classical.byContradiction
  intro ne
  have exactSize := independent_triple_fiber n u v w hu hv hw huv huw hvw (Ne.symm ne) a b c
  have le : mass n (fun x => Edge n a u x ∧ Edge n b v x ∧ Edge n c w x) ≤
      total n (fun x => tripleInd a b c (dot n u x) (dot n v x) (dot n w x)) := by
    apply total_mono
    intro x
    let P := Edge n a u x ∧ Edge n b v x ∧ Edge n c w x
    have one : P → tripleInd a b c (dot n u x) (dot n v x) (dot n w x) = 1 := by
      intro h
      exact if_pos ⟨h.1.2.2.2.symm, h.2.1.2.2.2.symm, h.2.2.2.2.2.symm⟩
    change (@ite Int P (Classical.propDecidable P) 1 0) ≤ _
    by_cases h : P
    · rw [if_pos h, one h]
      decide
    · rw [if_neg h]
      unfold tripleInd
      split <;> decide
  omega

end Erdos77Binary

#print axioms Erdos77Binary.dot_xor
#print axioms Erdos77Binary.independent_triple_fiber
#print axioms Erdos77Binary.overloaded_triple_forces_sum
