module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.GroupTheory.Perm.Finite

public section

namespace A154258

/-- The representation predicate in the upstream statement of A154258. -/
def Rep (n : ℕ) : Prop :=
  ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n

/-- A fixed admissible pair yields arbitrarily large representations in every
class for which the residual prime lies in a reduced residue class. -/
theorem unbounded_of_coprime_shift {M r a s t : ℕ} (hM : M ≠ 0)
    (ha : a.Coprime M) (hs : 1 < s) (ht : 1 < t)
    (ho : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (hr : a + Nat.fib s + Nat.fib t ^ 2 ≡ r [MOD M]) (B : ℕ) :
    ∃ n > B, n ≡ r [MOD M] ∧ Rep n := by
  obtain ⟨p, hpB, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq (B + 2) hM ha
  exact ⟨p + Nat.fib s + Nat.fib t ^ 2, by omega,
    ((hpa.add_right _).add_right _).trans hr,
    p, s, t, hp, hp.odd_of_ne_two (by omega), hs, ht, ho, rfl⟩

/-- Equivalently, the supported residue class contains infinitely many represented integers. -/
theorem infinite_of_coprime_shift {M r a s t : ℕ} (hM : M ≠ 0)
    (ha : a.Coprime M) (hs : 1 < s) (ht : 1 < t)
    (ho : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
    (hr : a + Nat.fib s + Nat.fib t ^ 2 ≡ r [MOD M]) :
    Set.Infinite {n : ℕ | n ≡ r [MOD M] ∧ Rep n} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n, hn, hnr, hnrep⟩ := unbounded_of_coprime_shift hM ha hs ht ho hr B
  exact ⟨n, ⟨hnr, hnrep⟩, hn⟩

/-- The update on adjacent Fibonacci residues is invertible. -/
private def fibStep (M : ℕ) : Equiv.Perm (ZMod M × ZMod M) where
  toFun x := (x.2, x.1 + x.2)
  invFun x := (x.2 - x.1, x.1)
  left_inv x := by simp
  right_inv x := by simp

private lemma fibStep_pow (M n : ℕ) :
    ((fibStep M) ^ n) (0, 1) = ((Nat.fib n : ZMod M), (Nat.fib (n + 1) : ZMod M)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change ((Nat.fib (n + 1) : ZMod M),
      (Nat.fib n : ZMod M) + (Nat.fib (n + 1) : ZMod M)) = _
    simp only [Nat.succ_eq_add_one, show n + 1 + 1 = n + 2 by omega,
      Nat.fib_add_two, Nat.cast_add]

/-- An explicit common period, the order of the Fibonacci update on pairs modulo M. -/
theorem fib_period_multiple (M : ℕ) (hM : M ≠ 0) :
    ∃ d > 0, ∀ i k : ℕ, Nat.fib (i + d * k) ≡ Nat.fib i [MOD M] := by
  haveI : NeZero M := ⟨hM⟩
  refine ⟨orderOf (fibStep M), orderOf_pos _, ?_⟩
  intro i k
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hh := fibStep_pow M (i + orderOf (fibStep M) * k)
  rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one, fibStep_pow] at hh
  exact (congrArg Prod.fst hh).symm

/-- One representation modulo a positive modulus gives arbitrarily large
representations in the same class, retaining its prime and its squared term. -/
theorem unbounded_of_represented {M n : ℕ} (hM : M ≠ 0) (hn : Rep n) (B : ℕ) :
    ∃ N > B, N ≡ n [MOD M] ∧ Rep N := by
  obtain ⟨p, s, t, hp, hpo, hs, ht, ho, rfl⟩ := hn
  obtain ⟨d, hd, hperiod⟩ := fib_period_multiple (2 * M) (Nat.mul_ne_zero (by decide) hM)
  let j := s + d * (B + 5)
  have hj : B + 5 ≤ j := by
    exact le_trans (Nat.le_mul_of_pos_left _ hd) (Nat.le_add_left _ _)
  have hcon : Nat.fib j ≡ Nat.fib s [MOD 2 * M] := hperiod _ _
  have hconM := hcon.of_dvd (show M ∣ 2 * M from dvd_mul_left _ _)
  have hcon2 := hcon.of_dvd (show 2 ∣ 2 * M from dvd_mul_right _ _)
  have hodd : Odd (Nat.fib j) ∨ Odd (Nat.fib t) := by
    rcases ho with hos | hot
    · left
      rw [Nat.odd_iff] at hos ⊢
      exact Eq.trans hcon2 hos
    · exact Or.inr hot
  have hlarge := Nat.le_fib_self (show 5 ≤ j by omega)
  exact ⟨p + Nat.fib j + Nat.fib t ^ 2, by omega, (hconM.add_left p).add_right _,
    p, j, t, hp, hpo, by omega, ht, hodd, rfl⟩

/-- For any residue of any positive modulus, the represented set is either empty
or infinite. In particular a nonempty finite exceptional class is impossible. -/
theorem infinite_iff_nonempty {M r : ℕ} (hM : M ≠ 0) :
    Set.Infinite {n : ℕ | n ≡ r [MOD M] ∧ Rep n} ↔
      ∃ n : ℕ, n ≡ r [MOD M] ∧ Rep n := by
  constructor
  · intro hinf
    exact hinf.nonempty
  · rintro ⟨n, hnr, hn⟩
    apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨N, hN, hNn, hNr⟩ := unbounded_of_represented hM hn B
    exact ⟨N, ⟨hNn.trans hnr, hNr⟩, hN⟩

/-- Every residue modulo every prime power contains infinitely many represented integers:
the admissible shifts 2 and 3 differ by one, so one residual is coprime to the prime. -/
theorem infinite_prime_power (q k r : ℕ) (hq : q.Prime) :
    Set.Infinite {n : ℕ | n ≡ r [MOD q ^ k] ∧ Rep n} := by
  let M := q ^ k
  have hM : 0 < M := pow_pos hq.pos _
  let a := r + 3 * M - 3
  have hbase : a + 3 = r + 3 * M := by dsimp [a]; omega
  have hr : a + 3 ≡ r [MOD M] := by
    rw [hbase]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
  by_cases hqa : q ∣ a
  · have hqa' : ¬ q ∣ a + 1 := by
      intro hnext
      have hone : q ∣ 1 := (Nat.dvd_add_right hqa).mp hnext
      exact hq.not_dvd_one hone
    apply infinite_of_coprime_shift (M := M) (s := 2) (t := 2) (a := a + 1)
      hM.ne' ((hq.coprime_iff_not_dvd.mpr hqa').symm.pow_right k)
      (by decide) (by decide) (by decide)
    change a + 1 + 1 + 1 ≡ r [MOD M]
    simpa only [Nat.add_assoc] using hr
  · apply infinite_of_coprime_shift (M := M) (s := 3) (t := 2) (a := a)
      hM.ne' ((hq.coprime_iff_not_dvd.mpr hqa).symm.pow_right k)
      (by decide) (by decide) (by decide)
    simpa [Nat.fib, Nat.add_assoc] using hr

end A154258

#print axioms A154258.unbounded_of_coprime_shift
#print axioms A154258.infinite_of_coprime_shift

#print axioms A154258.infinite_iff_nonempty

#print axioms A154258.infinite_prime_power
