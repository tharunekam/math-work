module
public import Init
public section

/-! The enumeration checks every assignment of the four colours to the new
site's incident edges, with coordinates read least-significant digit first. -/
namespace Erdos132.Coverage

@[expose] def encodeRow : (n : Nat) → (Fin n → Fin 4) → Nat
  | 0, _ => 0
  | n+1, f => (f 0).val + 4 * encodeRow n (fun i => f i.succ)

@[expose] def digit (row index : Nat) : Fin 4 :=
  ⟨(row / 4^index) % 4, Nat.mod_lt _ (by decide)⟩

theorem encodeRow_lt (n : Nat) (f : Fin n → Fin 4) : encodeRow n f < 4^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    let t := encodeRow n (fun i => f i.succ)
    have ht : t < 4^n := ih (fun i => f i.succ)
    change (f 0).val + 4*t < 4^(n+1)
    calc
      _ < 4 + 4*t := Nat.add_lt_add_right (f 0).isLt _
      _ = 4*(t+1) := by rw [Nat.mul_succ, Nat.add_comm 4]
      _ ≤ 4*(4^n) := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt ht)
      _ = _ := by rw [Nat.pow_succ, Nat.mul_comm 4]

theorem digit_encodeRow (n : Nat) (f : Fin n → Fin 4) (i : Fin n) :
    digit (encodeRow n f) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      simp only [digit, encodeRow, Fin.val_zero, Nat.pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    · have step := ih (fun a => f a.succ) j
      apply Fin.ext
      have div4 : ((f 0).val + 4 * encodeRow n (fun a => f a.succ)) / 4 =
          encodeRow n (fun a => f a.succ) := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 4), Nat.div_eq_of_lt (f 0).isLt]
        exact Nat.zero_add _
      simpa only [digit, encodeRow, Fin.val_succ, Nat.pow_succ, Nat.mul_comm (4^j.val) 4,
        ← Nat.div_div_eq_div_mul, div4] using (congrArg Fin.val step)

end Erdos132.Coverage

#print axioms Erdos132.Coverage.encodeRow_lt
#print axioms Erdos132.Coverage.digit_encodeRow
