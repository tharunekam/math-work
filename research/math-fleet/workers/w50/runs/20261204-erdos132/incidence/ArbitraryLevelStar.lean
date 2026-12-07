import PlanarGram
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos132.ArbitraryLevelStar
open Erdos132.PlanarGram
noncomputable section

def level (j : ℕ) : ℤ := 4^j
def capacity (L : ℕ) : ℤ := (level L)^2+4
def radicand (L j : ℕ) : ℤ := capacity L * level j - 3 - (level j)^2
def centre : Plane := !₂[0,Real.sqrt 3]
def leaf (L j : ℕ) : Plane := !₂[Real.sqrt (radicand L j : ℝ),(level j : ℝ)]
def seed (L : ℕ) : ℝ := (capacity L : ℝ)-2*Real.sqrt 3

theorem radicand_pos {L j : ℕ} (hj : j < L) : 0 < radicand L j := by
  have one (i : ℕ) : 1 ≤ level i := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 4)
  have ord : level j ≤ level L := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 4) hj.le
  have step : level L ≤ (level L)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ level L by linarith only [one L])
      (sub_nonneg.mpr (one L))]
  have bound : 4 ≤ capacity L - level j := by dsimp only [capacity]; linarith
  have h := mul_le_mul_of_nonneg_right bound (show 0 ≤ level j by linarith only [one j])
  dsimp only [radicand]
  nlinarith only [h,one j]

private theorem level_mod (j : ℕ) : Int.ModEq 3 (level j) 1 := by
  have h : Int.ModEq 3 4 1 := by decide
  simpa only [level,one_pow] using Int.ModEq.pow j h

theorem radicand_mod (L j : ℕ) : radicand L j % 3 = 1 := by
  have c : Int.ModEq 3 (capacity L) (1^2+4) :=
    (Int.ModEq.pow 2 (level_mod L)).add (Int.ModEq.refl 4)
  have h := ((c.mul (level_mod j)).sub (Int.ModEq.refl 3)).sub (Int.ModEq.pow 2 (level_mod j))
  exact h

theorem spoke {L j : ℕ} (hj : j < L) :
    sqDist centre (leaf L j) = (level j : ℝ)*seed L := by
  have hp : (0:ℝ) ≤ (radicand L j : ℝ) := by
    exact_mod_cast (radicand_pos hj).le
  have sq := Real.sq_sqrt hp
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [sqDist_coords]
  change (0-Real.sqrt (radicand L j : ℝ))^2 + (Real.sqrt 3-(level j : ℝ))^2 = _
  have eq : (radicand L j : ℝ) = (capacity L : ℝ)*(level j : ℝ)-3-(level j : ℝ)^2 := by
    unfold radicand
    push_cast <;> rfl
  dsimp only [seed]
  nlinarith only [sq,rt,eq]

/-- All noncentral sites have field-valued horizontal and vertical coordinates. -/
theorem frozen (K : Subfield ℝ) {x y u v : ℝ} (hx : x∈K) (hy : y∈K)
    (hu : u∈K) (hv : v∈K) : sqDist (!₂[x,y]) (!₂[u,v]) ∈ K := by
  rw [sqDist_coords]
  exact K.add_mem (K.pow_mem (K.sub_mem hx hu) 2) (K.pow_mem (K.sub_mem hy hv) 2)

/-- The geometric field test applies to every individual leaf. -/
theorem marked (K : Subfield ℝ) (excluded : Real.sqrt 3 ∉ K)
    {L j : ℕ} (hj : j<L) : sqDist centre (leaf L j) ∉ K := by
  rw [spoke hj]
  intro he
  have hn : (level j : ℝ) ≠ 0 := by unfold level; positivity
  have unscale := K.div_mem he (K.intCast_mem (level j))
  have id : (level j : ℝ) * seed L / (level j : ℝ) = seed L := by field_simp [hn]
  have unit : seed L ∈ K := id ▸ unscale
  have difference := K.sub_mem (K.intCast_mem (capacity L)) unit
  have twice : 2 * Real.sqrt 3 ∈ K := by simpa [seed] using difference
  have half := K.div_mem twice (K.natCast_mem 2)
  apply excluded
  convert half using 1 <;> ring

end
end Erdos132.ArbitraryLevelStar
#print axioms Erdos132.ArbitraryLevelStar.radicand_pos
#print axioms Erdos132.ArbitraryLevelStar.radicand_mod
#print axioms Erdos132.ArbitraryLevelStar.spoke
#print axioms Erdos132.ArbitraryLevelStar.frozen
#print axioms Erdos132.ArbitraryLevelStar.marked
