import Mathlib

namespace SunA154258.GrowingSquareMenu

private def fibStep (Q : ℕ) : Equiv.Perm (ZMod Q × ZMod Q) where
  toFun x := (x.2, x.1 + x.2)
  invFun x := (x.2 - x.1, x.1)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

private theorem state (Q n : ℕ) :
    ((fibStep Q) ^ n) (0,1) = ((Nat.fib n : ZMod Q), (Nat.fib (n + 1) : ZMod Q)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change ((Nat.fib (n + 1) : ZMod Q), (Nat.fib n : ZMod Q) + (Nat.fib (n + 1) : ZMod Q)) = _
    rw [Nat.fib_add_two, Nat.cast_add]

/-- Each prime sieve has a periodic progression of positive Fibonacci values equal to one modulo Q. -/
theorem one_progression (Q : ℕ) [NeZero Q] :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, Nat.fib (k * L + 2) ≡ 1 [MOD Q] := by
  classical
  let g := fibStep Q
  let L := orderOf g
  refine ⟨L,orderOf_pos g,?_⟩
  intro k
  have powers : g ^ (k * L + 2) = g ^ 2 := by
    rw [pow_add,Nat.mul_comm k L,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  have f := congrArg Prod.fst (state Q (k * L + 2))
  have f2 := congrArg Prod.fst (state Q 2)
  change ((g ^ (k * L + 2)) (0,1)).1 = (Nat.fib (k * L + 2) : ZMod Q) at f
  change ((g ^ 2) (0,1)).1 = (Nat.fib 2 : ZMod Q) at f2
  have castEq : ((Nat.fib (k * L + 2) : ℕ) : ZMod Q) = (1 : ZMod Q) := by
    rw [← f,powers,f2,Nat.fib_two,Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff _ 1 Q).mp (by simpa using castEq)

def residual (m i : ℕ) := m * m + 1 - Nat.fib i

private theorem residual_mod (m i q : ℕ) (small : Nat.fib i ≤ m * m + 1)
    (one : Nat.fib i ≡ 1 [MOD q]) : residual m i ≡ m * m [MOD q] := by
  apply Nat.ModEq.add_right_cancel one
  rw [residual,Nat.sub_add_cancel small]

def RoughWitness (B m i : ℕ) : Prop :=
  (m - 1) ^ 2 < residual m i ∧ residual m i < m ^ 2 ∧
  residual m i + Nat.fib i + (Nat.fib 2) ^ 2 = m ^ 2 + 2 ∧
  ∀ q : ℕ, q.Prime → q ≤ max B 2 → ¬ q ∣ residual m i

/-- Every sufficiently large prime root has K different rough residuals between consecutive squares. -/
theorem many_rough (B K : ℕ) :
    ∃ (L C : ℕ), 0 < L ∧
      ∀ (m : ℕ), m.Prime → C ≤ m →
      (∀ (k : ℕ), k < K → RoughWitness B m ((k + 1) * L + 2)) ∧
      (∀ (a b : ℕ), a < b → b < K →
        residual m ((b + 1) * L + 2) < residual m ((a + 1) * L + 2)) := by
  let bound := max B 2
  let Q := bound.factorial
  have : NeZero Q := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨L,hL,one⟩ := one_progression Q
  refine ⟨L, bound + Nat.fib (K * L + 2) + 3,hL,?_⟩
  intro m hm size
  have hroot : 2 ≤ m := hm.two_le
  change bound + Nat.fib (K * L + 2) + 3 ≤ m at size
  have fibCap : Nat.fib (K * L + 2) ≤ m := by omega
  have smaller (k : ℕ) (hk : k < K) : Nat.fib ((k + 1) * L + 2) ≤ m := by
    have lim := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hk)
    exact (Nat.fib_mono (Nat.add_le_add_right lim 2)).trans fibCap
  have sq : m ≤ m * m + 1 := by nlinarith
  constructor
  · intro k hk
    let i := (k + 1) * L + 2
    have hi : 2 < i := by
      have positive := Nat.mul_pos (Nat.succ_pos k) hL
      exact Nat.add_lt_add_right positive 2
    have above : 1 < Nat.fib i := by
      simpa using (Nat.fib_lt_fib (m := 2) (by decide)).2 hi
    have xle : Nat.fib i ≤ m := smaller k hk
    have sum : residual m i + Nat.fib i = m * m + 1 := Nat.sub_add_cancel (xle.trans sq)
    change (m - 1) ^ 2 < residual m i ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · cases m with
      | zero => omega
      | succ n => simp only [Nat.succ_sub_one]; nlinarith
    · nlinarith
    · rw [sum,Nat.fib_two]; ring
    · intro q hq qle dvd
      have mem : q ∣ Q := Nat.dvd_factorial hq.pos qle
      have mod := residual_mod m i q (xle.trans sq) (Nat.ModEq.of_dvd mem (one (k + 1)))
      have dm := Nat.modEq_zero_iff_dvd.mp (mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd))
      have divm := (hq.dvd_mul.mp dm).elim id id
      rcases (Nat.dvd_prime hm).mp divm with eq | eq
      · exact hq.ne_one eq
      · have qb : q ≤ bound := qle
        omega
  · intro a b ab bk
    have ia := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ ab) hL
    have ff : Nat.fib ((a + 1) * L + 2) < Nat.fib ((b + 1) * L + 2) := Nat.fib_add_two_strictMono ia
    have aSum := Nat.sub_add_cancel ((smaller a (by omega)).trans sq)
    have bSum := Nat.sub_add_cancel ((smaller b bk).trans sq)
    unfold residual
    omega

#print axioms one_progression
#print axioms many_rough
end SunA154258.GrowingSquareMenu
