import Mathlib

namespace MO364725.Resume.ProjectedTransfer

theorem signed_cross_zero (a b c d : ℤ)
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (hz : c = 0 ↔ d = 0) (hm : |a*d-b*c| ≤ 1) :
    a*d = b*c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    norm_num at *

theorem signed_support_agreement {R : Type*} (a b : R → ℤ)
    (ha : ∀ r, a r = -1 ∨ a r = 0 ∨ a r = 1)
    (hb : ∀ r, b r = -1 ∨ b r = 0 ∨ b r = 1)
    (hz : ∀ r, a r = 0 ↔ b r = 0)
    (hm : ∀ r t, |a r*b t-b r*a t| ≤ 1) :
    (∀ r, a r = b r) ∨ (∀ r, a r = -b r) := by
  classical
  by_cases h : ∃ r, a r ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hj : b i ≠ 0 := fun hj => hi ((hz i).mpr hj)
    have hia : a i = -1 ∨ a i = 1 := by
      rcases ha i with h | h | h
      · exact Or.inl h
      · exact (hi h).elim
      · exact Or.inr h
    have hib : b i = -1 ∨ b i = 1 := by
      rcases hb i with h | h | h
      · exact Or.inl h
      · exact (hj h).elim
      · exact Or.inr h
    have hcross : ∀ j, a i*b j = b i*a j := fun j =>
      signed_cross_zero _ _ _ _ hia hib (ha j) (hb j) (hz j) (hm i j)
    rcases hia with h | h <;> rcases hib with h' | h'
    · left
      intro j
      have ht := hcross j
      rw [h,h'] at ht
      linarith
    · right
      intro j
      have ht := hcross j
      rw [h,h'] at ht
      linarith
    · right
      intro j
      have ht := hcross j
      rw [h,h'] at ht
      linarith
    · left
      intro j
      have ht := hcross j
      rw [h,h'] at ht
      linarith
  · left
    intro r
    have h0 : a r = 0 := by
      by_contra hn
      exact h ⟨r,hn⟩
    rw [h0,(hz r).mp h0]

theorem cast_ternary_eq_zero {K : Type*} [Field K] (x : ℤ)
    (hx : x = -1 ∨ x = 0 ∨ x = 1) : (x : K) = 0 ↔ x = 0 := by
  rcases hx with rfl | rfl | rfl <;> simp

theorem projected_sign_agreement {R S K : Type*} [Fintype S] [Field K]
    (a b : R → ℤ) (s : S → R)
    (ha : ∀ r, a r = -1 ∨ a r = 0 ∨ a r = 1)
    (hb : ∀ r, b r = -1 ∨ b r = 0 ∨ b r = 1)
    (hm : ∀ r t, |a r*b t-b r*a t| ≤ 1)
    (hspan : ∀ r, ∃ w : S → K,
      (a r : K) = ∑ i, w i * (a (s i) : K) ∧
      (b r : K) = ∑ i, w i * (b (s i) : K))
    (hz : ∀ i, a (s i) = 0 ↔ b (s i) = 0) :
    (∀ r, a r = b r) ∨ (∀ r, a r = -b r) := by
  classical
  have hs := signed_support_agreement (fun i => a (s i)) (fun i => b (s i))
    (fun i => ha (s i)) (fun i => hb (s i)) hz (fun i j => hm (s i) (s j))
  have hall : ∀ r, a r = 0 ↔ b r = 0 := by
    intro r
    obtain ⟨w,haw,hbw⟩ := hspan r
    rcases hs with h | h
    · have hh : (a r : K) = (b r : K) := by
        rw [haw,hbw]
        simp only [h]
      rw [← cast_ternary_eq_zero (K := K) _ (ha r),
        ← cast_ternary_eq_zero (K := K) _ (hb r), hh]
    · have hh : (a r : K) = -(b r : K) := by
        rw [haw,hbw]
        simp only [h,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
      rw [← cast_ternary_eq_zero (K := K) _ (ha r),
        ← cast_ternary_eq_zero (K := K) _ (hb r), hh]
      simp
  exact signed_support_agreement a b ha hb hall hm

theorem nonzero_pattern_capacity {C S : Type*} [Fintype C] [Fintype S]
    (f : C → S → Bool) (hi : Function.Injective f)
    (hn : ∀ j, f j ≠ fun _ => false) :
    Fintype.card C + 1 ≤ 2 ^ Fintype.card S := by
  classical
  let g : Option C → S → Bool := fun i =>
    match i with
    | none => fun _ => false
    | some j => f j
  have hg : Function.Injective g := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hn j h.symm).elim
    | some i =>
      cases j with
      | none => exact (hn i h).elim
      | some j => exact congrArg some (hi h)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective g hg

theorem projected_column_capacity {R C S K : Type*} [Fintype C] [Fintype S]
    [Field K] (A : R → C → ℤ) (s : S → R)
    (ha : ∀ r j, A r j = -1 ∨ A r j = 0 ∨ A r j = 1)
    (hm : ∀ r t j l, |A r j*A t l-A r l*A t j| ≤ 1)
    (hspan : ∀ r, ∃ w : S → K, ∀ j,
      (A r j : K) = ∑ i, w i * (A (s i) j : K))
    (hn : ∀ j, ∃ r, A r j ≠ 0)
    (hsep : ∀ j l, ((∀ r, A r j = A r l) ∨
      (∀ r, A r j = -A r l)) → j = l) :
    Fintype.card C + 1 ≤ 2 ^ Fintype.card S := by
  classical
  let f : C → S → Bool := fun j i => decide (A (s i) j ≠ 0)
  apply nonzero_pattern_capacity f
  · intro j l h
    have hz : ∀ i, A (s i) j = 0 ↔ A (s i) l = 0 := by
      intro i
      have hh := congrFun h i
      by_cases hj : A (s i) j = 0 <;> by_cases hl : A (s i) l = 0 <;>
        simp [f,hj,hl] at hh ⊢
    apply hsep j l
    apply projected_sign_agreement (K := K) (fun r => A r j) (fun r => A r l) s
      (fun r => ha r j) (fun r => ha r l) (fun r t => hm r t j l) _ hz
    intro r
    obtain ⟨w,hw⟩ := hspan r
    exact ⟨w,hw j,hw l⟩
  · intro j h
    obtain ⟨r,hr⟩ := hn j
    obtain ⟨w,hw⟩ := hspan r
    have hz : ∀ i, A (s i) j = 0 := by
      intro i
      have hh := congrFun h i
      by_contra hne
      simp [f,hne] at hh
    have hzero : (A r j : K) = 0 := by
      rw [hw j]
      simp [hz]
    exact hr ((cast_ternary_eq_zero (K := K) _ (ha r j)).mp hzero)

theorem cut_rank_lower (w u v b c d e r : ℕ)
    (hu : u = b+d) (hv : v = c+e) (hw₁ : w ≤ u)
    (hw₂ : w ≤ v) (hf : b+c < r) :
    w-d ≤ b ∧ w-e ≤ c ∧ b+c+1 ≤ r := by omega

theorem power_threshold_lower (b j n : ℕ) (h : n+1 ≤ b+j) :
    n+1-j ≤ b := by omega

end MO364725.Resume.ProjectedTransfer
