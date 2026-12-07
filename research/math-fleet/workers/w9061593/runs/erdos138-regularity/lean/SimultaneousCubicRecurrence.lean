import CubicPowerFreezing

namespace E138Regularity.Higher
open Classical

def simultaneousCubeBudget : ℕ→ℕ
  | 0=>0
  | m+1=>316*simultaneousCubeBudget m+105

/-- The pinned scalar cubic-recurrence theorem gives a single bounded positive
integer approximating a whole finite family of cubed-step phases. -/
theorem simultaneous_cubic_recurrence (m:ℕ) (a:Fin m→ℝ) (Q:ℕ) (hQ:1≤Q) :
    ∃ (d:ℕ) (z:Fin m→ℤ),1≤d ∧ d≤Q^(simultaneousCubeBudget m) ∧
      ∀ i,|a i*(d:ℝ)^3-(z i:ℝ)|≤(Q:ℝ)⁻¹ := by
  induction m generalizing Q with
  | zero =>
    exact ⟨1,fun i=>Fin.elim0 i,by decide,by simp [simultaneousCubeBudget],fun i=>Fin.elim0 i⟩
  | succ m ih =>
    have Qpos:(0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
    let big:=Q^316
    have hbig:1≤big := Nat.one_le_pow _ _ hQ
    obtain ⟨b,old,hb,capB,errB⟩ := ih (Fin.tail a) big hbig
    obtain ⟨c,new,hc,capC,errC⟩ :=
      cubic_recurrence_bounded (a 0*(b:ℝ)^3) Q hQ
    change c≤Q^105 at capC
    let vals:Fin (m+1)→ℤ := Fin.cons new (fun j=>old j*(c:ℤ)^3)
    refine ⟨b*c,vals,Nat.mul_pos hb hc,?_,?_⟩
    · calc
        b*c ≤ big^simultaneousCubeBudget m*Q^105 := Nat.mul_le_mul capB capC
        _ = Q^simultaneousCubeBudget (m+1) := by rw [simultaneousCubeBudget,Nat.pow_add,Nat.pow_mul]
    · intro i
      cases i using Fin.cases with
      | zero =>
        simpa only [vals,Fin.cons_zero,Nat.cast_mul,mul_pow,mul_assoc] using errC
      | succ j =>
        have small:=errB j
        have natural:(c:ℝ)≤(Q:ℝ)^105 := by exact_mod_cast capC
        have bound:(c:ℝ)^3≤(Q:ℝ)^315 := by
          calc
            _ ≤ ((Q:ℝ)^105)^3 := pow_le_pow_left₀ (by positivity) natural 3
            _ = _ := (pow_mul (Q:ℝ) 105 3).symm
        have eq:(big:ℝ)=(Q:ℝ)^315*(Q:ℝ) := by
          change ((Q^316:ℕ):ℝ)=(Q:ℝ)^315*(Q:ℝ)
          rw [Nat.cast_pow]
          exact pow_succ (Q:ℝ) 315
        have exactBound:((Q:ℝ)^315)*(big:ℝ)⁻¹=(Q:ℝ)⁻¹ := by
          rw [eq,mul_inv_rev]
          calc
            _ = ((Q:ℝ)^315*((Q:ℝ)^315)⁻¹)*(Q:ℝ)⁻¹ := by ring
            _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ Qpos.ne'),one_mul]
        calc
          |a j.succ*((b*c:ℕ):ℝ)^3-(vals j.succ:ℝ)|
              = |(a j.succ*(b:ℝ)^3-(old j:ℝ))*(c:ℝ)^3| := by
                congr 1
                simp only [vals,Fin.cons_succ,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul]
                ring
          _ = (c:ℝ)^3*|a j.succ*(b:ℝ)^3-(old j:ℝ)| := by rw [abs_mul,abs_of_nonneg (show 0≤(c:ℝ)^3 by positivity)];ring
          _ ≤ (Q:ℝ)^315*(big:ℝ)⁻¹ := mul_le_mul bound small (abs_nonneg _) (by positivity)
          _ = _ := exactBound

end E138Regularity.Higher