import GrowingSquareMenu

namespace SunA154258.GrowingSquareMenu

def secondResidual (m i t : ℕ) : ℕ := residual m i - (Nat.fib t ^ 2 - 1)

private theorem excludes (q m D r : ℕ) (hq : q.Prime) (hm : m.Prime)
    (hD : 0 < D) (small : D < m) (qd : q ∣ D) (eq : r ≡ m * m [MOD D]) : ¬q ∣ r := by
  intro qr
  have mod := Nat.ModEq.of_dvd qd eq
  have prod := Nat.modEq_zero_iff_dvd.mp (mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr qr))
  have dm : q ∣ m := (hq.dvd_mul.mp prod).elim id id
  have qle := Nat.le_of_dvd hD qd
  rcases (Nat.dvd_prime hm).mp dm with o | e
  · exact hq.ne_one o
  · omega

/-- Finite congruences force two actual coprime residuals, both free from divisors of Q. -/
theorem pair_of_periods {m Q t i : ℕ} (hm : m.Prime)
    (xlarge : 1 < Nat.fib i) (ylarge : 1 < Nat.fib t)
    (size : Nat.fib i + Nat.fib t ^ 2 ≤ m)
    (yMod : Nat.fib t ≡ 1 [MOD Q])
    (xMod : Nat.fib i ≡ 1 [MOD (Nat.fib t ^ 2 - 1)]) :
    let r := residual m i;
    let s := secondResidual m i t;
    (m - 1) ^ 2 < s ∧ s < r ∧ r < m ^ 2 ∧
    r + Nat.fib i + (Nat.fib 2) ^ 2 = m ^ 2 + 2 ∧
    s + Nat.fib i + (Nat.fib t) ^ 2 = m ^ 2 + 2 ∧
    r.Coprime s ∧ ∀ q : ℕ, q.Prime → q ∣ Q → ¬q ∣ r ∧ ¬q ∣ s := by
  let x := Nat.fib i
  let y := Nat.fib t
  let D := y ^ 2 - 1
  let r := residual m i
  let s := secondResidual m i t
  change 1 < x at xlarge
  change 1 < y at ylarge
  change x + y ^ 2 ≤ m at size
  change y ≡ 1 [MOD Q] at yMod
  change x ≡ 1 [MOD D] at xMod
  change (m - 1) ^ 2 < s ∧ s < r ∧ r < m ^ 2 ∧ r + x + _ = _ ∧ s + x + y ^ 2 = _ ∧ r.Coprime s ∧ _
  have ysq : 1 < y ^ 2 := by nlinarith
  have dD : D + 1 = y ^ 2 := Nat.sub_add_cancel (by omega)
  have Dpos : 0 < D := by omega
  have Dsmall : D < m := by omega
  have qD : Q ∣ D := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel' 1
    simpa only [dD, zero_add, one_pow] using yMod.pow 2
  have hroot := hm.two_le
  have bound : x ≤ m * m + 1 := by nlinarith
  have sr : r + x = m * m + 1 := Nat.sub_add_cancel bound
  have dLe : D ≤ r := by nlinarith
  have ss : s + D = r := Nat.sub_add_cancel dLe
  have mod : r ≡ m * m [MOD D] := by
    apply Nat.ModEq.add_right_cancel xMod
    rw [sr]
  have safe (q : ℕ) (hq : q.Prime) (qd : q ∣ D) : ¬q ∣ r :=
    excludes q m D r hq hm Dpos Dsmall qd mod
  refine ⟨?_,by omega,by nlinarith,?_,?_,?_,?_⟩
  · cases m with
    | zero => omega
    | succ n => simp only [Nat.succ_sub_one]; nlinarith
  · rw [sr,Nat.fib_two]; ring
  · nlinarith
  · by_contra h
    obtain ⟨q,hq,qr,qs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have qd := Nat.dvd_sub qr qs
    have sub : r - s = D := by omega
    rw [sub] at qd
    exact safe q hq qd qr
  · intro q hq qQ
    have qd := qQ.trans qD
    refine ⟨safe q hq qd,?_⟩
    intro qs
    exact safe q hq qd (ss ▸ Nat.dvd_add qs qd)

def CoprimePairWitness (B m i t : ℕ) : Prop :=
  let r := residual m i;
  let s := secondResidual m i t;
  (m - 1) ^ 2 < s ∧ s < r ∧ r < m ^ 2 ∧ r + Nat.fib i + (Nat.fib 2) ^ 2 = m ^ 2 + 2 ∧
  s + Nat.fib i + (Nat.fib t) ^ 2 = m ^ 2 + 2 ∧ r.Coprime s ∧
  ∀ (q : ℕ), q.Prime → q ≤ max B 2 → ¬ q ∣ r ∧ ¬ q ∣ s

/-- An arbitrary finite sieve leaves coprime admissible pairs on every sufficiently large prime root. -/
theorem many_coprime_pairs (B K : ℕ) :
    ∃ (t L C : ℕ), 2 < t ∧ 0 < L ∧ ∀ (m : ℕ), m.Prime → C ≤ m →
      ∀ (k : ℕ), k < K → CoprimePairWitness B m ((k + 1) * L + 2) t := by
  let H := max B 2
  let Q := H.factorial
  have : NeZero Q := ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨T,hT,yMod⟩ := one_progression Q
  let t := 1 * T + 2
  have ti : 2 < t := by dsimp [t]; omega
  have hy : 1 < Nat.fib t := by simpa using (Nat.fib_lt_fib (m := 2) (by decide)).2 ti
  let D := Nat.fib t ^ 2 - 1
  have hD : 0 < D := Nat.sub_pos_of_lt (show 1 < Nat.fib t ^ 2 by nlinarith)
  have : NeZero D := ⟨Nat.ne_of_gt hD⟩
  obtain ⟨L,hL,xMod⟩ := one_progression D
  refine ⟨t,L,Nat.fib (K * L + 2) + Nat.fib t ^ 2,ti,hL,?_⟩
  intro m hm hmSize k hk
  let i := (k + 1) * L + 2
  have pos := Nat.mul_pos (Nat.succ_pos k) hL
  have ti' : 2 < i := Nat.add_lt_add_right pos 2
  have hx : 1 < Nat.fib i := by simpa using (Nat.fib_lt_fib (m := 2) (by decide)).2 ti'
  have si := Nat.fib_mono (Nat.add_le_add_right (Nat.mul_le_mul_right L (Nat.succ_le_of_lt hk)) 2)
  have siz : Nat.fib i + Nat.fib t ^ 2 ≤ m := (Nat.add_le_add_right si _).trans hmSize
  obtain ⟨lo,lt,hi,eqr,eqs,coprime,small⟩ :=
    pair_of_periods hm hx hy siz (yMod 1) (xMod (k + 1))
  exact ⟨lo,lt,hi,eqr,eqs,coprime,fun q hq qb => small q hq (Nat.dvd_factorial hq.pos qb)⟩

#print axioms many_coprime_pairs
end SunA154258.GrowingSquareMenu
