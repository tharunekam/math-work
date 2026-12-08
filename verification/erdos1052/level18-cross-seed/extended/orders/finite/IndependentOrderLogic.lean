prelude
import IndependentOrderCheck
import Init.Omega
import Init.Data.List.Nat.Range

/-! The complementary small-divisor certificate covers all proper divisors. -/
namespace L18IndependentOrders

theorem powSteps_spec (m b : Nat) : ∀ f e : Nat, e < 16^f → powSteps m b f e = b^e % m
  | 0, e, bound => by
    have h : e = 0 := by rw [Nat.pow_zero] at bound; omega
    subst e
    rfl
  | f+1, e, bound => by
    have smaller : e / 16 < 16 ^ f := by rw [Nat.pow_succ] at bound; omega
    rw [powSteps, powSteps_spec m b f (e/16) smaller]
    rw [Nat.mul_mod ((b^(e/16)%m)^16) (b^(e%16)) m, ← Nat.pow_mod, ← Nat.mul_mod,
        ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (e/16) 16, Nat.div_add_mod]

private theorem residue_eq {q v : Nat} (h : v < 5000) :
    residue q v = 53^(524288*v) % q := by
  unfold residue
  apply powSteps_spec
  change 524288*v < 4294967296
  omega

private theorem divides_small_pair {d v : Nat} (bound : d < 5000)
    (dv : v ∣ d) : v < 72 ∨ d/v < 72 := by
  have fac := Nat.div_mul_cancel dv
  by_cases hv : v < 72
  · exact Or.inl hv
  · right
    by_cases hq : d/v < 72
    · exact hq
    · have hv' : 72 ≤ v := by omega
      have hq' : 72 ≤ d/v := by omega
      have too := Nat.mul_le_mul hq' hv'
      omega

theorem verified {d q : Nat} (hit : check (d,q) = true) :
    (0 < d ∧ 2 < q) ∧ 53^(524288*d) % q = 1 ∧
      ∀ v, v ∣ d → v < d → 53^(524288*v) % q ≠ 1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
  obtain ⟨⟨⟨pos, bound, hq⟩, full⟩, checks⟩ := hit
  refine ⟨⟨pos, hq⟩, (residue_eq bound).symm.trans full, ?_⟩
  intro v dv lt
  have get (s : Nat) (small : s < 72) (div : s ∣ d) :
      proper q d s = true ∧ proper q d (d/s) = true := by
    have h := List.all_eq_true.mp checks s (List.mem_range.mpr small)
    simpa [div] using h
  have ok : proper q d v = true := by
    rcases divides_small_pair bound dv with small | small
    · exact (get v small dv).1
    · have fac := Nat.div_mul_cancel dv
      have cd : d/v ∣ d := ⟨v, fac.symm⟩
      have cp : 0 < d/v := by
        by_cases z : d/v = 0
        · rw [z, Nat.zero_mul] at fac
          omega
        · exact Nat.pos_of_ne_zero z
      have recov : d/(d/v) = v := by
        calc
          d/(d/v) = ((d/v)*v)/(d/v) := congrArg (fun n => n/(d/v)) fac.symm
          _ = v := Nat.mul_div_cancel_left _ cp
      simpa only [recov] using (get (d/v) small cd).2
  simpa [proper, Nat.not_le_of_gt lt, residue_eq (Nat.lt_trans lt bound)] using ok

end L18IndependentOrders
