import QueueMomentUnits
import QueueFactorialInduction
import QueueEnergyRadius

noncomputable section
namespace WastlundQueueMomentStage
open WastlundQueueMomentUnits WastlundQueueBinomialTranslation

/-- One full row of factorial bounds. The previous row is the array f,
extended by zero at its missing upper degree. -/
theorem bound (j : ℕ) (a b E : ℝ) (s p c : ℂ) (f t A T y : ℕ → ℂ)
    (ha : 0 ≤ a) (hb : 0 < b) (hE : 0 ≤ E) (hbs : b^2=a^2+2500*E^2)
    (hs : ‖s‖ ≤ E) (hp : ‖p‖ ≤ E) (hc : ‖c‖ ≤ 1)
    (hf : ∀ l ≤ j, ‖f l‖ ≤ size a l) (h0 : t 0=1) (h1 : t 1=0)
    (hrow : ∀ l, l+1 ≤ j → t (l+1)=A (l+1)*tr s (l+1) f-
      ((l:ℂ)+1)*T (l+1)*c*s*t l+
      ((l:ℂ)+1)*T (l+1)*p*(t l-tr s l f))
    (hA : ∀ l, l+1 ≤ j → ‖A (l+1)‖ ≤ 1)
    (hT : ∀ l, l+1 ≤ j → ‖T (l+1)‖ ≤ 3)
    (hcoef : ∀ l, l+2 ≤ j → A (l+2)-T (l+2)*c= -T (l+2)*y (l+2))
    (hy : ∀ l, l+2 ≤ j → ‖y (l+2)‖ ≤ 3*(1-‖A (l+2)‖))
    (hgap : ∀ l, l+2 ≤ j → 2*‖1-A (l+1)‖ ≤ (17/6)*Real.sqrt (1-‖A (l+2)‖)) :
    ∀ l ≤ j, ‖t l‖ ≤ size b l := by
  let η := E/b
  let U l := unit b l (t l)
  let V l := unit b l (tr s l f)
  let O l := unit b l (f l)
  let R l := unit b l (tr s l f-f l-(l:ℂ)*s*tr s (l-1) f)
  obtain ⟨hab,hsmall,_⟩ := WastlundQueueEnergyRadius.local_bounds a b E ha hb hE hbs 2 le_rfl
  have hη : 0 ≤ η := div_nonneg hE hb.le
  have hηb : η*b=E := div_mul_cancel₀ E hb.ne'
  have he' : ‖s‖ ≤ η*b := hηb.symm ▸ hs
  have hf' (l : ℕ) (hl : l ≤ j) : ‖f l‖ ≤ (l.factorial:ℝ)*b^l :=
    (hf l hl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab l) (by positivity))
  have hscale (x : ℂ) (hx : ‖x‖ ≤ E) : ‖x/(b:ℂ)‖ ≤ η := by
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact div_le_div_of_nonneg_right hx hb.le
  have hV (l : ℕ) (hl : l ≤ j) : ‖V l‖ ≤ 2 := by
    apply (norm_bound hb l _ _).mpr
    rw [mul_comm (size b l)]
    exact WastlundQueueFactorialTranslation.shifted l s b η hb.le hη
      (hsmall.trans (by norm_num)) he' f (fun d h => hf' d (h.trans hl))
  have hS := WastlundQueueFactorialInduction.stage j U V O R A T y (s/(b:ℂ)) (p/(b:ℂ)) c η
    hη hsmall (hscale s hs) (hscale p hp) hc
    (by simp [U,unit,coeff,size,h0]) (by simp [U,unit,h1]) hV
    (fun l hl => WastlundQueueMomentUnits.row hb l _ _ _ _ _ _ _ _ _ (hrow l hl)) hA hT
    (fun l _ => by
      dsimp only [V,O,R]
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show l+2-1=l+1 by omega,
        show (l:ℂ)+1+1=(l:ℂ)+2 by ring] using
        WastlundQueueMomentUnits.shift hb (l+1) (tr s (l+2) f) (f (l+2)) s (tr s (l+1) f))
    (fun l hl => (WastlundQueueMomentUnits.old ha hb (l+2) _ (hf _ hl)).trans
      (WastlundQueueEnergyRadius.local_bounds a b E ha hb hE hbs (l+2) (by omega)).2.2)
    (fun l hl => by
      apply (norm_bound hb _ _ _).mpr
      have h := WastlundQueueFactorialTranslation.remainder l s b η hb.le hη
        (hsmall.trans (by norm_num)) he' f (fun d h => hf' d (h.trans hl))
      dsimp only [size]
      simp only [Nat.cast_add,Nat.cast_ofNat,show l+2-1=l+1 by omega]
      convert h using 1 <;> ring)
    hcoef hy hgap
  intro l hl
  simpa only [mul_one] using (norm_bound hb l (t l) 1).mp (hS l hl)

end WastlundQueueMomentStage
