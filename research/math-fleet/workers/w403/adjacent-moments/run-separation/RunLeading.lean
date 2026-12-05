import LeadingMoment

namespace AdjacentMoments.RunLeading
open LeadingMoment

theorem rising3 (m : Nat) : 2*rising 3 m = (m+1)*(m+2)*rising 1 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rising]
    rw [← Nat.mul_assoc,ih]
    have ha : 3+m=m+1+2 := by omega
    have hb : 1+m=m+1 := by omega
    rw [ha,hb]
    ac_rfl

theorem factorial_le {m n : Nat} (h : m≤n) : rising 1 m ≤ rising 1 n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    simpa only [rising,Nat.mul_one] using Nat.mul_le_mul_left (rising 1 _) (show 1≤1+_ by omega)

theorem exponential_gap (m : Nat) (hm : 5≤m) : 2*(m+1)*(m+2)≤3*2^m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : m=5
    · subst m; decide
    · have hs : 5≤m-1 := by omega
      have ha := ih (m-1) (by omega) hs
      have h₁ : (m-1)+1=m := by omega
      have h₂ : (m-1)+2=m+1 := by omega
      rw [h₁,h₂] at ha
      have h₃ := Nat.mul_le_mul_right 2 ha
      have h₄ := Nat.mul_le_mul_left (2*(m+1)) (show m+2≤m*2 by omega)
      have he : 2*(m+1)*(m*2) = 2*m*(m+1)*2 := by ac_rfl
      rw [he] at h₄
      have hp : 2^m=2^(m-1)*2 := by
        conv => lhs; rw [← h₁,Nat.pow_succ]
      rw [hp,← Nat.mul_assoc 3]
      exact Nat.le_trans h₄ h₃

/-- Comparison for arbitrary supports whose dyadic mask forces at least the indicated product. -/
theorem no_equal_moments (S T : List Nat)
    (h4 : ∀ x ∈ T, 4≤x) (hm : 5≤T.length) (hc : T.length≤S.length)
    (hp : 2^T.length*T.prod≤S.prod) :
    moment 3 T < moment 1 S := by
  obtain ⟨_,higher⟩ := twoSided 3 4 (by decide) (by decide) T h4
  have lower : rising 1 S.length*S.prod ≤ moment 1 S := by
    rw [moment_eq]
    have bound (f : Nat → Nat) (n : Nat) : f n ≤ prefixSum f n := by
      cases n with
      | zero => exact Nat.le_refl _
      | succ k => exact Nat.le_add_left _ _
    simpa [term,top] using bound (term 1 S) S.length
  have num := exponential_gap T.length hm
  have scaled := Nat.mul_le_mul_right (rising 1 T.length*T.prod) num
  have htop : 4*(rising 3 T.length*T.prod) =
      (2*(T.length+1)*(T.length+2))*(rising 1 T.length*T.prod) := by
    calc
      _ = 2*(2*rising 3 T.length)*T.prod := by rw [show 4=2*2 by decide];ac_rfl
      _ = _ := by rw [rising3];ac_rfl
  rw [← htop] at scaled
  have size := Nat.mul_le_mul (factorial_le hc) hp
  have swap : (3*2^T.length)*(rising 1 T.length*T.prod) =
      3*(rising 1 T.length*(2^T.length*T.prod)) := by ac_rfl
  rw [swap] at scaled
  have capping := Nat.mul_le_mul_left 3 (Nat.le_trans size lower)
  have hlt := Nat.lt_of_lt_of_le higher (Nat.le_trans scaled capping)
  omega

#print axioms no_equal_moments
end AdjacentMoments.RunLeading
