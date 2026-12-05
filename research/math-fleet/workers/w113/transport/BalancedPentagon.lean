import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace W113.BalancedPentagon

def orderedEnergy (a b c d e : ℝ) : ℝ := 2 * (a*c + a*d + b*d + b*e + c*e)

def selection (a b c d e total cap : ℝ) : Prop :=
  ∃ u v x y z : ℝ, (0 ≤ u ∧ u ≤ a) ∧ (0 ≤ v ∧ v ≤ b) ∧
    (0 ≤ x ∧ x ≤ c) ∧ (0 ≤ y ∧ y ≤ d) ∧ (0 ≤ z ∧ z ≤ e) ∧
    u+v+x+y+z = total/2 ∧ orderedEnergy u v x y z ≤ cap

/-- Take a maximizing independent pair on a cyclically relabeled pentagon.
Only its two comparisons to the opposite consecutive pairs are needed. -/
theorem maximize_pair (a b c d e total : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ht : a+b+c+d+e=total) (hcd : c+d ≤ a+b) (hde : d+e ≤ a+b) :
    selection a b c d e total (max 0 ((a+b)*(total/2-(a+b)))) := by
  have ht0 : 0 ≤ total := by linarith
  by_cases h : total/2 ≤ a+b
  · by_cases h' : total/2 ≤ a
    · refine ⟨total/2,0,0,0,0,⟨by linarith,h'⟩,⟨le_rfl,hb⟩,⟨le_rfl,hc⟩,
        ⟨le_rfl,hd⟩,⟨le_rfl,he⟩,by ring,?_⟩
      simpa [orderedEnergy] using le_max_left (0:ℝ) ((a+b)*(total/2-(a+b)))
    · refine ⟨a,total/2-a,0,0,0,⟨ha,le_rfl⟩,⟨by linarith,by linarith⟩,
        ⟨le_rfl,hc⟩,⟨le_rfl,hd⟩,⟨le_rfl,he⟩,by ring,?_⟩
      simpa [orderedEnergy] using le_max_left (0:ℝ) ((a+b)*(total/2-(a+b)))
  · let r := total/2-(a+b)
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrc : r ≤ c := by dsimp [r] at *; linarith
    have hre : r ≤ e := by dsimp [r] at *; linarith
    rcases le_total a b with hab | hba
    · refine ⟨a,b,r,0,0,⟨ha,le_rfl⟩,⟨hb,le_rfl⟩,⟨hr,hrc⟩,
        ⟨le_rfl,hd⟩,⟨le_rfl,he⟩,by dsimp [r]; ring,?_⟩
      refine le_trans ?_ (le_max_right _ _)
      change 2*(a*r+a*0+b*0+b*0+r*0) ≤ (a+b)*r
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) hr]
    · refine ⟨a,b,0,0,r,⟨ha,le_rfl⟩,⟨hb,le_rfl⟩,⟨le_rfl,hc⟩,
        ⟨le_rfl,hd⟩,⟨hr,hre⟩,by dsimp [r]; ring,?_⟩
      refine le_trans ?_ (le_max_right _ _)
      change 2*(a*0+a*0+b*0+b*r+0*r) ≤ (a+b)*r
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) hr]

/-- In the light-pair branch the three remaining pairs give M ≥ (2P − 9/25)/3. -/
theorem three_pair_margin (p m : ℝ) (hp : 9/20 ≤ p) (hl : (2*p-9/25)/3 ≤ m)
    (hm : m ≤ p/2) : p*(1-p)/8 + m*(p/2-m) ≤ 1/25-1/5625 := by
  let l := (2*p-9/25)/3
  have hml : 0 ≤ m-l := by dsimp [l]; linarith
  have hfac : 0 ≤ m+l-p/2 := by dsimp [l]; linarith
  have hmono : m*(p/2-m) ≤ l*(p/2-l) := by
    nlinarith [mul_nonneg hml hfac]
  dsimp [l] at hmono
  nlinarith [sq_nonneg (p-81/170)]

end W113.BalancedPentagon

#print axioms W113.BalancedPentagon.maximize_pair
#print axioms W113.BalancedPentagon.three_pair_margin
