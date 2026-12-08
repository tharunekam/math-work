import PowerSizedOriginalFourthCubeWindows

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- Choose the actual nested prime beyond twice the original cubic
window width. This preserves its signed interval support after the
next pullback and keeps the original quantitative length and gain. -/
theorem power_sized_fourth_cube_wide_rebased_windows (α : ℝ) (ap : 0<α) :
    ∃ β : ℝ, 0<β ∧ β≤1 ∧ (α≤1 → (α/2)^938402940405061582≤β) ∧ ∃ C E p₀ : ℕ, 0<C ∧ 0<E ∧
      ∀ (p : ℕ) [Fact p.Prime], p₀≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 4 → ZMod p,
        ∏ w : Fin 4 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L p' : ℕ) (b : Fin 2 → ZMod p) (q : ZMod p),
        p<C*(L+2)^E ∧ 0<L ∧ q≠0 ∧ 3*(2*L)≤p ∧ 8*(3*(2*L))*q.val≤p ∧
        ∃ pr : p'.Prime, 2*(3*(2*L))<p' ∧ p'≤4*(3*(2*L)) ∧
          PackedOriginalQuadraticCorrelations p' L pr f b q β := by
  obtain ⟨β,bp,bu,gain,C,E,t,cp,ep,all⟩ := quantitative_fourth_cube_packed_rebased_windows α ap 2 (by decide) le_rfl
  refine ⟨β,bp,bu,gain,C,E,C*(t+1)^E,cp,ep,?_⟩
  intro p inst large f hf high
  letI : Fact p.Prime := inst
  obtain ⟨B,bt,lo,hi⟩ := largest_polynomial_original_side C E p t cp ep large
  obtain ⟨L,p',b,q,wide,rest⟩ := all B p (by simpa only [max_eq_left bt] using lo) f hf high
  exact ⟨L,p',b,q,hi.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),by
    simpa only [show (4:ℕ)=2*2 by decide,Nat.mul_assoc] using rest⟩


end E138Regularity.Higher
