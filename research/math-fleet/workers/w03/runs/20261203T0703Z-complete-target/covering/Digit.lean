import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace W03Covering

lemma digit_or_power_dvd (p N : ℕ) (hp : 0 < p) (z : ℤ) :
    ((p ^ N : ℕ) : ℤ) ∣ z ∨
      ∃ i : ℕ, i < N ∧ ∃ ξ : Fin p, 1 ≤ ξ.val ∧
        ((p ^ (i + 1) : ℕ) : ℤ) ∣ z - (ξ.val : ℤ) * ((p ^ i : ℕ) : ℤ) := by
  have hpz : (0 : ℤ) < p := by omega
  induction N with
  | zero => exact Or.inl (by simp)
  | succ N ih =>
    rcases ih with hN | ⟨i, hi, ξ, hξ, hdiv⟩
    · obtain ⟨t, ht⟩ := hN
      by_cases hpt : (p : ℤ) ∣ t
      · obtain ⟨u, hu⟩ := hpt
        apply Or.inl
        refine ⟨u, ?_⟩
        rw [ht, hu]
        simp only [pow_succ, Nat.cast_mul, mul_assoc]
      · have hr0 : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t (ne_of_gt hpz)
        have hrlt : t % (p : ℤ) < p := Int.emod_lt_of_pos t hpz
        have hrne : t % (p : ℤ) ≠ 0 := by
          intro h
          exact hpt (Int.dvd_iff_emod_eq_zero.mpr h)
        let ξ : Fin p := ⟨(t % (p : ℤ)).toNat, by omega⟩
        have hξz : (ξ.val : ℤ) = t % (p : ℤ) := Int.toNat_of_nonneg hr0
        have hξpos : 1 ≤ ξ.val := by dsimp [ξ]; omega
        apply Or.inr
        refine ⟨N, Nat.lt_succ_self N, ξ, hξpos, ?_⟩
        obtain ⟨u, hu⟩ := Int.dvd_self_sub_emod (x := t) (m := (p : ℤ))
        refine ⟨u, ?_⟩
        rw [ht, hξz]
        calc
          ((p ^ N : ℕ) : ℤ) * t - (t % (p : ℤ)) * ((p ^ N : ℕ) : ℤ) =
              ((p ^ N : ℕ) : ℤ) * (t - t % (p : ℤ)) := by ring
          _ = ((p ^ (N + 1) : ℕ) : ℤ) * u := by
            rw [hu]
            simp only [pow_succ, Nat.cast_mul, mul_assoc]
    · exact Or.inr ⟨i, Nat.lt_trans hi (Nat.lt_succ_self N), ξ, hξ, hdiv⟩

end W03Covering
