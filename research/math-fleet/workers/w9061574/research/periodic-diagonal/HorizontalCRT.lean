import Mathlib

namespace Erdos203Work.PeriodicDiagonal

set_option maxRecDepth 10000

def extraHit (t : ℕ) : Bool := t % 11 == 0 || t % 23 == 0

theorem extra_count : (List.range 253).countP extraHit = 33 := by decide

private theorem undo_shift {k l t : ℕ} :
    k + 19*l ≡ t [MOD 253] ↔ k ≡ t + 234*l [MOD 253] := by
  constructor
  · intro h
    have hu : k + 19*l + 234*l ≡ k [MOD 253] := by
      rw [show k + 19*l + 234*l = k + 253*l by omega]
      exact Nat.add_mul_mod_self_left k 253 l
    exact hu.symm.trans (h.add_right _)
  · intro h
    have hu : t + 234*l + 19*l ≡ t [MOD 253] := by
      rw [show t + 234*l + 19*l = t + 253*l by omega]
      exact Nat.add_mul_mod_self_left t 253 l
    exact (h.add_right _).trans hu

theorem unique_horizontal (l : ℕ) (i : Fin 720) (t : Fin 253) :
    ∃! k : Fin (720*253), k.val ≡ i.val [MOD 720] ∧ k.val+19*l ≡ t.val [MOD 253] := by
  have cop : Nat.Coprime 720 253 := by decide
  let w := Nat.chineseRemainder cop i.val (t.val + 234*l)
  have hw : w.val < 720*253 := Nat.chineseRemainder_lt_mul cop i.val (t.val + 234*l) (by decide) (by decide)
  refine ⟨⟨w.val, hw⟩, ⟨w.property.1, undo_shift.mpr w.property.2⟩, ?_⟩
  intro k h
  apply Fin.ext
  have he := Nat.chineseRemainder_modEq_unique cop h.1 (undo_shift.mp h.2)
  change k.val % (720*253) = w.val % (720*253) at he
  simpa only [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt hw] using he

theorem lift_multiplicity (b : Bool) :
    (List.range 253).countP (fun t => b || extraHit t) = if b then 253 else 33 := by
  cases b <;> decide

end Erdos203Work.PeriodicDiagonal
