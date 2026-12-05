import W34OrderFourArithmetic

/-! # Integer coordinates and parity of order-four character sums -/

namespace W34OrderFourCounts

open W34GroupFourier W34OrderFourArithmetic

variable {G : Type*} [AddCommGroup G]

theorem values_four {χ : AddChar G ℂ} (h4 : (χ+χ)+(χ+χ)=0) (a : G) :
    (χ a)^4=1 := by
  have h := congrArg (fun ψ : AddChar G ℂ => ψ a) h4
  change ((χ+χ)+(χ+χ)) a = (0 : AddChar G ℂ) a at h
  simp only [AddChar.add_apply, AddChar.zero_apply] at h
  linear_combination h

theorem amplitude_coordinates (A : Finset G) (χ : AddChar G ℂ)
    (h4 : (χ+χ)+(χ+χ)=0) :
    ∃ u v k : ℤ, amplitude A χ = (u:ℂ)+(v:ℂ)*Complex.I ∧
      amplitude A (χ+χ) = (k:ℂ) ∧
      (A.card:ℤ)%2=(u+v)%2 ∧ (A.card:ℤ)%2=k%2 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0,0,0,by simp [amplitude],by simp [amplitude],by simp,by simp⟩
  | @insert a A ha ih =>
    obtain ⟨u,v,k,huv,hk,hp,hp'⟩ := ih
    have hadd (ψ : AddChar G ℂ) : amplitude (insert a A) ψ = ψ a + amplitude A ψ := by
      simp [amplitude,ha]
    have hcard : ((insert a A).card:ℤ)=(A.card:ℤ)+1 := by simp [ha]
    rcases fourth_root_cases (values_four h4 a) with hz | hz | hz | hz
    · refine ⟨u+1,v,k+1,?_,?_,?_,?_⟩
      · rw [hadd,hz,huv]; push_cast; ring
      · rw [hadd,AddChar.add_apply,hz,hk]; push_cast; ring
      · rw [hcard]; omega
      · rw [hcard]; omega
    · refine ⟨u-1,v,k+1,?_,?_,?_,?_⟩
      · rw [hadd,hz,huv]; push_cast; ring
      · rw [hadd,AddChar.add_apply,hz,hk]; push_cast; ring
      · rw [hcard]; omega
      · rw [hcard]; omega
    · refine ⟨u,v+1,k-1,?_,?_,?_,?_⟩
      · rw [hadd,hz,huv]; push_cast; ring
      · rw [hadd,AddChar.add_apply,hz,hk,Complex.I_mul_I]; push_cast; ring
      · rw [hcard]; omega
      · rw [hcard]; omega
    · refine ⟨u,v-1,k-1,?_,?_,?_,?_⟩
      · rw [hadd,hz,huv]; push_cast; ring
      · rw [hadd,AddChar.add_apply,hz,hk,neg_mul_neg,Complex.I_mul_I]; push_cast; ring
      · rw [hcard]; omega
      · rw [hcard]; omega

end W34OrderFourCounts
