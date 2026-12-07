import Mathlib

namespace SunA154258.FixedMenu

/-- A prime above any prescribed bound splits a positive offset as a nonzero square.
It can be chosen coprime to a previously installed modulus. -/
private theorem split_offset (d M B : ℕ) (hd : 0 < d) (hM : 0 < M) :
    ∃ q x : ℕ, q.Prime ∧ B < q ∧ M.Coprime q ∧ x.Coprime q ∧ x ^ 2 ≡ d [MOD q] := by
  let T := 2 * (M * B.factorial)
  have factorPos : 0 < M * B.factorial := Nat.mul_pos hM (Nat.factorial_pos _)
  have tLarge : 2 ≤ T := by dsimp [T]; omega
  have lower : T ^ 2 ≤ d * T ^ 2 := Nat.le_mul_of_pos_left _ hd
  have valLarge : 3 ≤ d * T ^ 2 := by nlinarith
  let N := d * T ^ 2 - 1
  have plus : N + 1 = d * T ^ 2 := by dsimp [N]; omega
  obtain ⟨q, hq, qN⟩ := Nat.exists_prime_and_dvd (n := N) (by dsimp [N]; omega)
  have avoid : ¬ q ∣ d * T ^ 2 := by
    intro hh
    have one := Nat.dvd_sub hh qN
    rw [← plus] at one
    exact hq.not_dvd_one (by simpa using one)
  have noT : ¬ q ∣ T := by
    intro ht
    apply avoid
    rw [pow_two]
    exact ht.trans (dvd_mul_of_dvd_right (dvd_mul_right T T) d)
  have mx : M ∣ T := ⟨2 * B.factorial, by dsimp [T]; ring⟩
  have fx : B.factorial ∣ T := ⟨2 * M, by dsimp [T]; ring⟩
  have bound : B < q := by
    by_contra! le
    exact noT ((Nat.dvd_factorial hq.pos le).trans fx)
  have unit : ¬ q ∣ d * T := by
    intro qx
    apply avoid
    exact qx.trans ⟨T, by ring⟩
  have one : d * T ^ 2 ≡ 1 [MOD q] := by
    have mod := (Nat.modEq_zero_iff_dvd.mpr qN).add_right 1
    simpa only [plus, zero_add] using mod
  refine ⟨q, d * T, hq, bound, (hq.coprime_iff_not_dvd.mpr (fun h => noT (h.trans mx))).symm,
    (hq.coprime_iff_not_dvd.mpr unit).symm, ?_⟩
  simpa only [show (d * T) ^ 2 = d * (d * T ^ 2) by ring, mul_one] using one.mul_left d

private theorem extend (a M B d : ℕ) (hM : 0 < M) (ha : a.Coprime M) (hd : 0 < d) :
    ∃ q b : ℕ, q.Prime ∧ B < q ∧ b.Coprime (M * q) ∧ b ≡ a [MOD M] ∧ b ^ 2 ≡ d [MOD q] := by
  obtain ⟨q, x, hq, size, cop, unit, square⟩ := split_offset d M B hd hM
  obtain ⟨b, ba, bx⟩ := Nat.chineseRemainder cop a x
  refine ⟨q, b, hq, size, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩, ba, (bx.pow 2).trans square⟩
  · simpa only [Nat.Coprime, ba.gcd_eq] using ha
  · simpa only [Nat.Coprime, bx.gcd_eq] using unit

private def Locks (B Q b d q : ℕ) : Prop :=
  q.Prime ∧ B < q ∧ q ∣ Q ∧ b ^ 2 ≡ d [MOD q]

private theorem Locks.lift {B Q b d q R c : ℕ} (lock : Locks B Q b d q)
    (qr : Q ∣ R) (cb : c ≡ b [MOD Q]) : Locks B R c d q :=
  ⟨lock.1, lock.2.1, lock.2.2.1.trans qr, ((cb.of_dvd lock.2.2.1).pow 2).trans lock.2.2.2⟩

private theorem layer (D : Finset ℕ) (positive : ∀ d ∈ D, 0 < d) (B M a : ℕ)
    (hM : 0 < M) (ha : a.Coprime M) :
    ∃ Q b : ℕ, 0 < Q ∧ b.Coprime Q ∧ M ∣ Q ∧ b ≡ a [MOD M] ∧
      ∀ d ∈ D, ∃ q : ℕ, Locks B Q b d q := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨M, a, hM, ha, dvd_refl _, Nat.ModEq.rfl, by simp⟩
  | @insert d D fresh ih =>
    obtain ⟨Q, b, hQ, hb, mQ, ba, prior⟩ := ih (fun e he => positive e (Finset.mem_insert_of_mem he))
    obtain ⟨q, c, hq, large, unit, cb, square⟩ :=
      extend b Q B d hQ hb (positive d (Finset.mem_insert_self _ _))
    have div : Q ∣ Q * q := dvd_mul_right _ _
    refine ⟨Q * q, c, Nat.mul_pos hQ hq.pos, unit, mQ.trans div, (cb.of_dvd mQ).trans ba, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | old
    · exact ⟨q, hq, large, dvd_mul_left _ _, square⟩
    · obtain ⟨t, ht⟩ := prior e old
      exact ⟨t, ht.lift div cb⟩

private theorem layers (D : Finset ℕ) (positive : ∀ d ∈ D, 0 < d) (B M a k : ℕ)
    (hM : 0 < M) (ha : a.Coprime M) :
    ∃ Q b : ℕ, 0 < Q ∧ b.Coprime Q ∧ M ∣ Q ∧ b ≡ a [MOD M] ∧
      ∀ d ∈ D, ∃ ps : Finset ℕ, ps.card = k ∧ ∀ q ∈ ps, Locks B Q b d q := by
  classical
  induction k with
  | zero => exact ⟨M, a, hM, ha, dvd_refl _, Nat.ModEq.rfl, fun _ _ => ⟨∅, rfl, by simp⟩⟩
  | succ k ih =>
    obtain ⟨Q, b, hQ, hb, mQ, ba, prior⟩ := ih
    obtain ⟨R, c, hR, hc, qR, cb, nextLayer⟩ := layer D positive (B + Q) Q b hQ hb
    refine ⟨R, c, hR, hc, mQ.trans qR, (cb.of_dvd mQ).trans ba, ?_⟩
    intro d hd
    obtain ⟨ps, count, old⟩ := prior d hd
    obtain ⟨q, prime, large, div, square⟩ := nextLayer d hd
    have fresh : q ∉ ps := by
      intro mem
      have le := Nat.le_of_dvd hQ (old q mem).2.2.1
      omega
    refine ⟨insert q ps, by rw [Finset.card_insert_of_notMem fresh, count], ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | mem
    · exact ⟨prime, by omega, div, square⟩
    · exact (old p mem).lift qR cb

/-- For any fixed finite menu of positive offsets, a reduced progression of prime roots contains
arbitrarily large roots m for which every residual m²-d has k distinct proper prime divisors
above B. This applies even after the root is restricted to a prescribed reduced progression. -/
theorem many_prime_divisors (D : Finset ℕ) (positive : ∀ d ∈ D, 0 < d)
    (B k M a X : ℕ) (hM : 0 < M) (ha : a.Coprime M) :
    ∃ m > X, m.Prime ∧ m ≡ a [MOD M] ∧ ∀ d ∈ D, ∃ ps : Finset ℕ,
      ps.card = k ∧ ∀ q ∈ ps, q.Prime ∧ B < q ∧ q ∣ m ^ 2 - d ∧ q < m ^ 2 - d := by
  obtain ⟨Q, b, hQ, hb, mQ, ba, choices⟩ := layers D positive B M a k hM ha
  obtain ⟨m, hm, prime, mb⟩ := Nat.forall_exists_prime_gt_and_modEq (X + Q + D.sup id + 2) hQ.ne' hb
  refine ⟨m, by omega, prime, (mb.of_dvd mQ).trans ba, ?_⟩
  intro d hd
  obtain ⟨ps, count, locked⟩ := choices d hd
  refine ⟨ps, count, ?_⟩
  intro q mem
  obtain ⟨hq, bound, div, square⟩ := locked q mem
  have dmax : d ≤ D.sup id := Finset.le_sup (f := id) hd
  have qle := Nat.le_of_dvd hQ div
  have mpos : 0 < m := prime.pos
  have sqLarge : m ≤ m ^ 2 := by nlinarith
  have eq := ((mb.of_dvd div).pow 2).trans square
  exact ⟨hq, bound, (Nat.modEq_iff_dvd' (by omega)).mp eq.symm, by omega⟩

#print axioms many_prime_divisors
end SunA154258.FixedMenu
