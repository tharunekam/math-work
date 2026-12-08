import CubicFreezing

set_option exponentiation.threshold 150000

namespace E138Regularity.Higher
open Classical

def simultaneousSquareBudget : ℕ→ℕ
  | 0=>0
  | m+1=>131073*simultaneousSquareBudget m+65536

/-- The pinned scalar square-recurrence theorem gives a single bounded positive
integer approximating a whole finite family of squared-step phases. -/
theorem simultaneous_square_recurrence (m:ℕ) (a:Fin m→ℝ) (Q:ℕ) (hQ:1≤Q) :
    ∃ (d:ℕ) (z:Fin m→ℤ),1≤d ∧ d≤Q^(simultaneousSquareBudget m) ∧
      ∀ i,|a i*(d:ℝ)^2-(z i:ℝ)|≤(Q:ℝ)⁻¹ := by
  induction m generalizing Q with
  | zero =>
    exact ⟨1,fun i=>Fin.elim0 i,by decide,by simp [simultaneousSquareBudget],fun i=>Fin.elim0 i⟩
  | succ m ih =>
    have Qpos:(0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
    let big:=Q^131073
    have hbig : 1 ≤ big := Nat.one_le_pow 131073 Q hQ
    obtain ⟨b,old,hb,capB,errB⟩ := ih (Fin.tail a) big hbig
    obtain ⟨c,new,hc,capC,errC⟩ :=
      E138Regularity.CubicFreezing.quadratic_recurrence (a 0*(b:ℝ)^2) Q hQ
    change c≤Q^65536 at capC
    let vals:Fin (m+1)→ℤ := Fin.cons new (fun j=>old j*(c:ℤ)^2)
    refine ⟨b*c,vals,Nat.mul_pos hb hc,?_,?_⟩
    · calc
        b*c ≤ big^simultaneousSquareBudget m*Q^65536 := Nat.mul_le_mul capB capC
        _ = Q^simultaneousSquareBudget (m+1) := by rw [simultaneousSquareBudget,Nat.pow_add,Nat.pow_mul]
    · intro i
      cases i using Fin.cases with
      | zero =>
        simpa only [vals,Fin.cons_zero,Nat.cast_mul,mul_pow,mul_assoc] using errC
      | succ j =>
        have small:=errB j
        have natural:(c:ℝ)≤(Q:ℝ)^65536 := by exact_mod_cast capC
        have bound:(c:ℝ)^2≤(Q:ℝ)^131072 := by
          calc
            _ ≤ ((Q:ℝ)^65536)^2 := pow_le_pow_left₀ (by positivity) natural 2
            _ = _ := (pow_mul (Q:ℝ) 65536 2).symm
        have eq:(big:ℝ)=(Q:ℝ)^131072*(Q:ℝ) := by
          change ((Q^131073:ℕ):ℝ)=(Q:ℝ)^131072*(Q:ℝ)
          rw [Nat.cast_pow]
          exact pow_succ (Q:ℝ) 131072
        have exactBound:((Q:ℝ)^131072)*(big:ℝ)⁻¹=(Q:ℝ)⁻¹ := by
          rw [eq,mul_inv_rev]
          calc
            _ = ((Q:ℝ)^131072*((Q:ℝ)^131072)⁻¹)*(Q:ℝ)⁻¹ := by ring
            _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ Qpos.ne'),one_mul]
        calc
          |a j.succ*((b*c:ℕ):ℝ)^2-(vals j.succ:ℝ)|
              = |(a j.succ*(b:ℝ)^2-(old j:ℝ))*(c:ℝ)^2| := by
                congr 1
                simp only [vals,Fin.cons_succ,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul]
                ring
          _ = (c:ℝ)^2*|a j.succ*(b:ℝ)^2-(old j:ℝ)| := by rw [abs_mul,abs_of_nonneg (sq_nonneg (c:ℝ)),mul_comm]
          _ ≤ (Q:ℝ)^131072*(big:ℝ)⁻¹ := mul_le_mul bound small (abs_nonneg _) (by positivity)
          _ = _ := exactBound

end E138Regularity.Higher