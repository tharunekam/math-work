import QueueFactorialStep

noncomputable section
namespace WastlundQueueFactorialInduction

/-- Induction over all degrees in one tilted row. All moments are expressed
in units d!b^d, and e,p are the normalized changes of center. -/
theorem stage (j : ℕ) (U V O R A T y : ℕ → ℂ) (e p c : ℂ) (η : ℝ)
    (hη : 0 ≤ η) (hs : η ≤ 1/50) (he : ‖e‖ ≤ η) (hp : ‖p‖ ≤ η)
    (hc : ‖c‖ ≤ 1) (h₀ : U 0=1) (h₁ : U 1=0)
    (hV : ∀ l ≤ j, ‖V l‖ ≤ 2)
    (hrow : ∀ l, l+1 ≤ j → U (l+1)=A (l+1)*V (l+1)-T (l+1)*c*e*U l+
      T (l+1)*p*(U l-V l))
    (hA : ∀ l, l+1 ≤ j → ‖A (l+1)‖ ≤ 1)
    (hT : ∀ l, l+1 ≤ j → ‖T (l+1)‖ ≤ 3)
    (hExpand : ∀ l, l+2 ≤ j → V (l+2)=O (l+2)+e*V (l+1)+R (l+2))
    (hO : ∀ l, l+2 ≤ j → ‖O (l+2)‖ ≤ 1-2500*η^2)
    (hR : ∀ l, l+2 ≤ j → ‖R (l+2)‖ ≤ 2*η^2)
    (hcoef : ∀ l, l+2 ≤ j → A (l+2)-T (l+2)*c= -T (l+2)*y (l+2))
    (hy : ∀ l, l+2 ≤ j → ‖y (l+2)‖ ≤ 3*(1-‖A (l+2)‖))
    (hgap : ∀ l, l+2 ≤ j → 2*‖1-A (l+1)‖ ≤ (17/6)*Real.sqrt (1-‖A (l+2)‖)) :
    ∀ d ≤ j, ‖U d‖ ≤ 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    obtain _|d := d
    · simp [h₀]
    obtain _|l := d
    · simp [h₁]
    change l+2 ≤ j at hd
    change ‖U (l+2)‖ ≤ 1
    have hl : l+1 ≤ j := by omega
    have hu := ih (l+1) (by omega) hl
    have hu0 := ih l (by omega) (by omega)
    have hD : U (l+1)-V (l+1)=(A (l+1)-1)*V (l+1)-
        T (l+1)*c*e*U l+T (l+1)*p*(U l-V l) := by
      rw [hrow l hl]
      ring
    have hlow : ‖U l-V l‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [hV l (by omega)])
    have hprev := WastlundQueueFactorialStep.difference _ _ _ _ _ _ _ _ _ η hη
      hD (hV _ hl) (hT _ hl) hc he hp hu0 hlow
    let g := 1-‖A (l+2)‖
    have hg : 0 ≤ g := sub_nonneg.mpr (hA (l+1) hd)
    have hg1 : g ≤ 1 := sub_le_self _ (norm_nonneg _)
    have hsharp : ‖U (l+1)-V (l+1)‖ ≤ (17/6)*Real.sqrt g+12*η :=
      hprev.trans (add_le_add_right (hgap l hd) _)
    have hflow : U (l+2)=A (l+2)*(O (l+2)+R (l+2))-T (l+2)*y (l+2)*e*V (l+1)+
        T (l+2)*(p-c*e)*(U (l+1)-V (l+1)) := by
      rw [hrow (l+1) hd,hExpand l hd]
      linear_combination (e*V (l+1))*(hcoef l hd)
    exact WastlundQueueFactorialStep.advance _ _ _ _ _ _ _ _ _ _ _ η g (Real.sqrt g)
      hη hs hg hg1 (Real.sqrt_nonneg _) (Real.sq_sqrt hg) (by dsimp [g]; ring)
      hflow (hO _ hd) (hR _ hd) (hT (l+1) hd) (hy _ hd) he (hV _ hl) hp hc hsharp

end WastlundQueueFactorialInduction
