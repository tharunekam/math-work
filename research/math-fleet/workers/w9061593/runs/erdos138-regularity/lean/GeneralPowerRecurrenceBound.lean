import GeneralPowerRecurrence

namespace E138Regularity.Higher

/-- A power bound uniform in the integer approximation denominator, with
the degree fixed. -/
private def HasPowerBound (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ Q : ℕ, 2≤Q → f Q≤Q^e

private theorem bound_const (c : ℕ) : HasPowerBound (fun _=>c) := by
  exact ⟨c,fun Q h => (show c<2^c from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h c)⟩

private theorem bound_id : HasPowerBound (fun Q=>Q) := ⟨1,fun Q _ => by simp⟩

private theorem bound_mul {f g : ℕ → ℕ} (hf : HasPowerBound f) (hg : HasPowerBound g) :
    HasPowerBound (fun Q=>f Q*g Q) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun Q h=>?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (ha Q h) (hb Q h)

private theorem bound_add {f g : ℕ → ℕ} (hf : HasPowerBound f) (hg : HasPowerBound g) :
    HasPowerBound (fun Q=>f Q+g Q) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun Q h=>?_⟩
  have pos : 0<Q := by omega
  have first := (ha Q h).trans (Nat.pow_le_pow_right pos (le_max_left a b))
  have second := (hb Q h).trans (Nat.pow_le_pow_right pos (le_max_right a b))
  calc
    _ ≤ Q^(max a b)+Q^(max a b) := Nat.add_le_add first second
    _ = Q^(max a b)*2 := (Nat.mul_two _).symm
    _ ≤ Q^(max a b)*Q := Nat.mul_le_mul_left _ h
    _ = _ := (pow_succ _ _).symm

private theorem bound_pow {f : ℕ → ℕ} (hf : HasPowerBound f) (k : ℕ) :
    HasPowerBound (fun Q=>(f Q)^k) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*k,fun Q h=>?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (ha Q h) k

private theorem all_overlap_budgets_polynomial (j : ℕ) (f : ℕ → ℕ) (hf : HasPowerBound f) :
    HasPowerBound (fun Q=>overlapLoss (f Q) j) ∧
    HasPowerBound (fun Q=>overlapProduct (f Q) j) ∧
    HasPowerBound (fun Q=>overlapFinal (f Q) j) := by
  induction j generalizing f with
  | zero => exact ⟨bound_const 0,bound_const 1,hf⟩
  | succ j ih =>
      have sq := bound_pow hf 2
      have scale := bound_mul (bound_const 4) sq
      have cap := bound_mul (bound_const 8) sq
      obtain ⟨loss,prod,final⟩ := ih _ scale
      exact ⟨bound_add cap loss,bound_mul cap prod,final⟩

theorem all_degree_horizon_polynomial (j : ℕ) :
    ∃ C : ℕ, ∀ Q : ℕ, 2≤Q → powerRecurrenceHorizon j Q≤Q^C := by
  have qs := bound_pow bound_id 2
  have start := bound_mul (bound_const 4) qs
  obtain ⟨loss,prod,final⟩ := all_overlap_budgets_polynomial j _ start
  have v := bound_mul (bound_mul (bound_const (j+1).factorial) qs) prod
  have scale := bound_mul (bound_mul final (bound_pow v j)) bound_id
  exact bound_add (bound_add (bound_add (bound_mul (bound_const 2) loss)
    (bound_mul (bound_const 2) v)) scale) (bound_const 1)

/-- Every real coefficient returns close to an integer along a positive
power on a scale polynomial in the accuracy denominator, uniformly in the
coefficient and denominator. -/
theorem all_degree_polynomial_recurrence (j : ℕ) :
    ∃ C : ℕ, ∀ (α:ℝ) (Q:ℕ), 1≤Q → ∃ (r:ℕ) (z:ℤ),
      1≤r ∧ r≤Q^C ∧ |α*(r:ℝ)^(j+1)-(z:ℝ)|≤(Q:ℝ)⁻¹ := by
  obtain ⟨C,hC⟩ := all_degree_horizon_polynomial j
  refine ⟨C,fun α Q q1=>?_⟩
  rcases eq_or_lt_of_le q1 with rfl|q2
  · refine ⟨1,round α,le_rfl,by simp,?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one,one_pow,mul_one,inv_one]
    linarith
  · obtain ⟨r,z,positive,bound,accurate⟩ := power_recurrence_all_degrees j α Q q2.le
    exact ⟨r,z,positive,bound.trans (hC Q q2),accurate⟩

end E138Regularity.Higher
