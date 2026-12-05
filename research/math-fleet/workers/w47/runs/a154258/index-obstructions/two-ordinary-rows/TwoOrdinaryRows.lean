import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace A154258.TwoOrdinaryRows

def state (m n : Nat) := (Nat.fib n % m, Nat.fib (n+1) % m)
private def step (m : Nat) (v : Nat × Nat) := (v.2,(v.1+v.2)%m)

private theorem state_step (m n : Nat) : state m (n+1) = step m (state m n) := by
  apply Prod.ext
  · rfl
  · change Nat.fib (n+2)%m = (Nat.fib n %m + Nat.fib (n+1)%m)%m
    rw [Nat.fib_add_two]
    exact Nat.add_mod _ _ _

private theorem reduce_state (m T : Nat) (cycle : state m T = state m 0) (n : Nat) :
    state m n = state m (n%T) := by
  have period (i : Nat) : state m (i+T) = state m i := by
    induction i with
    | zero => simpa using cycle
    | succ i ih =>
      calc
        state m (i+1+T) = step m (state m (i+T)) := by
          rw [show i+1+T = i+T+1 by omega]
          exact state_step m (i+T)
        _ = step m (state m i) := congrArg _ ih
        _ = state m (i+1) := (state_step m i).symm
  have it (i k : Nat) : state m (i+T*k) = state m i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,period,ih]
  simpa only [Nat.mod_add_div] using it (n%T) (n/T)

def checked (m a v T : Nat) (columns : List Nat) : Bool :=
  (List.range T).all fun i =>
    let h := v + Nat.fastFib i ^ 2
    columns.any fun q => decide (1 < q ∧ q ∣ m ∧ a % q = h % q ∧ (q + h) % m ≠ a)

theorem omitted {m a v T : Nat} (ha : a < m) (hT : 0 < T) (columns : List Nat)
    (cycle : state m T = state m 0) (bound : checked m a v T columns = true)
    (p t : Nat) (hp : p.Prime) : (p + v + Nat.fib t ^ 2) % m ≠ a := by
  intro reaches
  let h := v + Nat.fastFib (t % T) ^ 2
  have fibmod : Nat.fib t ≡ Nat.fastFib (t % T) [MOD m] := by
    rw [Nat.fastFib_eq]
    exact congrArg Prod.fst (reduce_state m T cycle t)
  have shiftmod : v + Nat.fib t ^ 2 ≡ h [MOD m] := (fibmod.pow 2).add_left v
  have exactmod : p + (v + Nat.fib t ^ 2) ≡ a [MOD m] := by
    change (p + (v + Nat.fib t ^ 2)) % m = a % m
    rw [← Nat.add_assoc, reaches, Nat.mod_eq_of_lt ha]
  have reduced : p + h ≡ a [MOD m] := (shiftmod.add_left p).symm.trans exactmod
  have ix : t % T ∈ List.range T := List.mem_range.mpr (Nat.mod_lt _ hT)
  have cell := List.all_eq_true.mp bound (t % T) ix
  obtain ⟨q, _, hit⟩ := List.any_eq_true.mp cell
  have cert : 1 < q ∧ q ∣ m ∧ a % q = h % q ∧ (q + h) % m ≠ a := of_decide_eq_true hit
  obtain ⟨positive, factor, same, unequal⟩ := cert
  have remq : p + h ≡ 0 + h [MOD q] := by
    rw [Nat.zero_add]
    exact (reduced.of_dvd factor).trans same
  have divides : q ∣ p := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' h remq)
  have eq := (hp.eq_one_or_self_of_dvd q divides).resolve_left (by omega)
  apply unequal
  rw [eq]
  exact (show (p + h) % m = a % m from reduced).trans (Nat.mod_eq_of_lt ha)

private theorem cycle1647030 : state 1647030 240 = state 1647030 0 := by
  change (Nat.fib 240 % 1647030, Nat.fib 241 % 1647030) = (0, 1)
  rw [← Nat.fastFib_eq 240, ← Nat.fastFib_eq 241]
  decide +kernel

private theorem cycle67528230 : state 67528230 240 = state 67528230 0 := by
  change (Nat.fib 240 % 67528230, Nat.fib 241 % 67528230) = (0, 1)
  rw [← Nat.fastFib_eq 240, ← Nat.fastFib_eq 241]
  decide +kernel

theorem even_rows_impossible (p t : Nat) (hp : p.Prime) :
    (p + Nat.fib 2 + Nat.fib t ^ 2) % 1647030 ≠ 1230386 ∧
    (p + Nat.fib 3 + Nat.fib t ^ 2) % 1647030 ≠ 1230386 := by
  constructor
  · exact omitted (v := 1) (by decide) (by decide) [2,3,5,7,11,23,31] cycle1647030
      (by decide +kernel) p t hp
  · exact omitted (v := 2) (by decide) (by decide) [2,3,5,7,11,23,31] cycle1647030
      (by decide +kernel) p t hp

theorem odd_rows_impossible (p t : Nat) (hp : p.Prime) :
    (p + Nat.fib 2 + Nat.fib t ^ 2) % 67528230 ≠ 27922217 ∧
    (p + Nat.fib 4 + Nat.fib t ^ 2) % 67528230 ≠ 27922217 := by
  constructor
  · exact omitted (v := 1) (by decide) (by decide) [2,3,5,7,11,23,31,41] cycle67528230
      (by decide +kernel) p t hp
  · exact omitted (v := 3) (by decide) (by decide) [2,3,5,7,11,23,31,41] cycle67528230
      (by decide +kernel) p t hp

end A154258.TwoOrdinaryRows

#print axioms A154258.TwoOrdinaryRows.even_rows_impossible
#print axioms A154258.TwoOrdinaryRows.odd_rows_impossible
