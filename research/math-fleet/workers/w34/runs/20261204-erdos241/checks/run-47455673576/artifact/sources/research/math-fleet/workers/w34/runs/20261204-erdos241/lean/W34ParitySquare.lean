import W34OrderFourGap

/-! # Order-two character sums of a perfect signed B3 set -/

open scoped ComplexConjugate

namespace W34ParitySquare

open W34GroupSigned W34GroupFourier W34OrderFourGap

variable {G : Type*} [AddCommGroup G]

theorem sign_value {χ : AddChar G ℂ} (h2 : χ+χ=0) (a : G) :
    χ a=1 ∨ χ a= -1 := by
  have h := congrArg (fun ψ : AddChar G ℂ => ψ a) h2
  change (χ+χ) a=(0 : AddChar G ℂ) a at h
  simp only [AddChar.add_apply, AddChar.zero_apply] at h
  have he : (χ a-1)*(χ a+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linear_combination h)

theorem sign_sum (A : Finset G) (χ : AddChar G ℂ) (h2 : χ+χ=0) :
    ∃ k : ℤ, amplitude A χ=(k:ℂ) ∧ (A.card:ℤ)%2=k%2 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp [amplitude],by simp⟩
  | @insert a A ha ih =>
    obtain ⟨k,hk,hpar⟩ := ih
    have hf : amplitude (insert a A) χ=χ a+amplitude A χ := by simp [amplitude,ha]
    have hc : ((insert a A).card:ℤ)=(A.card:ℤ)+1 := by simp [ha]
    rcases sign_value h2 a with h | h
    · refine ⟨k+1,?_,?_⟩
      · rw [hf,h,hk]; push_cast; ring
      · rw [hc]; omega
    · refine ⟨k-1,?_,?_⟩
      · rw [hf,h,hk]; push_cast; ring
      · rw [hc]; omega

variable [Fintype G] [DecidableEq G]

theorem square_of_perfect_odd {A : Finset G} (hB3 : IsB3 A) (hodd : Odd A.card)
    (hS : signedSupport A=Finset.univ) {χ : AddChar G ℂ} (hn : χ ≠ 0) (h2 : χ+χ=0) :
    ∃ k : ℤ, k%2=1 ∧ k^2=(A.card:ℤ)-2 := by
  obtain ⟨k,hk,hpar⟩ := sign_sum A χ h2
  have hm : (A.card:ℤ)%2=1 := by obtain ⟨b,hb⟩ := hodd; omega
  have hk0 : k≠0 := by omega
  refine ⟨k,by omega,?_⟩
  have h := perfect_nonprincipal_cubic hB3 hS hn
  rw [h2,amplitude_zero,hk] at h
  have hr := congrArg Complex.re h
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im] at hr
  have hi : (k^2-((A.card:ℤ)-2))*k=0 := by
    have e : ((k:ℝ)^2-((A.card:ℝ)-2))*(k:ℝ)=0 := by nlinarith only [hr]
    exact_mod_cast e
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right hk0)

end W34ParitySquare
