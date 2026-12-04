import Mathlib
import OMAStatements.S_mo_259626

/-!
Formalization of the Chinese remainder argument for value gaps posted by
@RGerhardt-Pressmind on the Left to Solve page for MathOverflow 259626.
-/
namespace MathFleet.W28.PolynomialGaps

private theorem primesAbove (b : ℕ) :
    ∃ P : ℕ → ℕ, StrictMono P ∧
      ∀ i, b < P i ∧ (P i).Prime ∧ P i % 4 = 3 := by
  classical
  choose step hgt hprime hmod using fun t : ℕ =>
    Nat.forall_exists_prime_gt_and_modEq t (q := 4) (a := 3) (by decide) (by decide)
  let P : ℕ → ℕ := Nat.rec (step b) (fun _ prev => step prev)
  have hmono : StrictMono P := strictMono_nat_of_lt_succ (fun i => hgt (P i))
  refine ⟨P, hmono, fun i => ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le (show b < P 0 from hgt b) (hmono.monotone (Nat.zero_le i))
  · cases i with
    | zero => exact ⟨hprime b, hmod b⟩
    | succ j => exact ⟨hprime (P j), hmod (P j)⟩

private theorem excludeSum {n p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (hr : Nat.ModEq (p ^ 2) n p) : ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ n :=
    (hr.dvd_iff (show p ∣ p ^ 2 by simp [pow_two])).mpr (dvd_refl p)
  have hnd : ¬ p ^ 2 ∣ n := by
    intro hh
    have hsmall := Nat.le_of_dvd hp.pos ((hr.dvd_iff (dvd_refl (p ^ 2))).mp hh)
    have hlarge : p < p ^ 2 := by
      simpa [pow_two] using (Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos)
    omega
  have hn : n ≠ 0 := by
    rintro rfl
    exact hnd (dvd_zero _)
  have hone : 1 ≤ padicValNat p n :=
    (padicValNat_dvd_iff_le (p := p) (n := 1) hn).mp (by simpa using hd)
  have htwo : ¬ 2 ≤ padicValNat p n := fun h =>
    hnd ((padicValNat_dvd_iff_le (p := p) (n := 2) hn).mpr h)
  intro hsum
  obtain ⟨k, hk⟩ := Nat.eq_sq_add_sq_iff.mp hsum p (hp.mem_primeFactors hd hn) hmod
  omega

theorem valueGaps : OMA.S_mo_259626.ValueGaps := by
  classical
  intro L B
  obtain ⟨P, hmono, hP⟩ := primesAbove (B + L)
  let s : Fin L → ℕ := fun i => P i.val ^ 2
  let a : Fin L → ℕ := fun i => P i.val - (B + i.val)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s Finset.univ
    (by
      intro i _
      exact pow_ne_zero _ (hP i.val).2.1.ne_zero)
    (by
      intro i _ j _ hij
      exact Nat.coprime_pow_primes 2 2 (hP i.val).2.1 (hP j.val).2.1
        (fun e => hij (Fin.ext (hmono.injective e))))
  refine ⟨B + k, by omega, ?_⟩
  intro i x y heq
  have hle : B + i.val ≤ P i.val := by
    have hb := (hP i.val).1
    have hi := i.isLt
    omega
  have hr := Nat.ModEq.add_right (B + i.val) (hk i (Finset.mem_univ i))
  change Nat.ModEq (P i.val ^ 2) (k + (B + i.val))
    (P i.val - (B + i.val) + (B + i.val)) at hr
  rw [Nat.sub_add_cancel hle] at hr
  have hres : Nat.ModEq (P i.val ^ 2) (B + k + i.val) (P i.val) := by
    rwa [show B + k + i.val = k + (B + i.val) by omega]
  apply excludeSum (hP i.val).2.1 (hP i.val).2.2 hres
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  have hcast : ((B + k + i.val : ℕ) : ℤ) =
      (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 := by
    simp only [Nat.cast_add, Int.natAbs_sq]
    push_cast at heq
    linarith
  exact_mod_cast hcast

end MathFleet.W28.PolynomialGaps
