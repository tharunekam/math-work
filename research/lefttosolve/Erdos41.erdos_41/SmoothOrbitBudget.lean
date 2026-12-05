module

prelude
public import CommonSmoothBrackets
public import TwoDilationBounds

@[expose] public section
namespace Erdos41.SmoothOrbitBudget
open CubicDilationObstruction CubicSlowVariation TwoDilationCounting CommonSmoothBrackets
open Set Filter
open scoped Topology

theorem dense_iff (A : Set ℕ) (P v : ℕ) (vp : 0<v) :
    v≤P*count A v ↔ 1≤(P:ℝ)*density A v := by
  have vr : (0:ℝ)<v := by exact_mod_cast vp
  unfold density
  rw [←mul_div_assoc,le_div_iff₀ vr,one_mul]
  exact_mod_cast (Iff.rfl : v≤P*count A v ↔ v≤P*count A v)

def Budget (z x y : ℝ) := -(1/8:ℝ)≤z*(x-y) ∧ z*(x-y)≤1/8

theorem eventually_budget (sets : ℕ→Set ℕ) (g : ℕ→ℕ) (s : ℕ) (z : ℝ)
    (flat : Tendsto (fun n => density (sets n) (s*g n)-density (sets n) (g n)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,Budget z (density (sets n) (s*g n)) (density (sets n) (g n)) := by
  have t := (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z)).mul flat
  simp only [mul_zero] at t
  have ev := t.eventually (Ioo_mem_nhds (by norm_num : -(1/8:ℝ)<0) (by norm_num : (0:ℝ)<1/8))
  filter_upwards [ev] with n h
  exact ⟨h.1.le,h.2.le⟩

private theorem count_identity (A : Set ℕ) (s v : ℕ) (sp : 0<s) (vp : 0<v) :
    (s:ℝ)*density A (s*v)*(v:ℝ)=(count A (s*v):ℝ) := by
  have sr : (s:ℝ)≠0 := by exact_mod_cast sp.ne'
  have vr : (v:ℝ)≠0 := by exact_mod_cast vp.ne'
  unfold density
  push_cast
  field_simp [sr,vr] <;> ring

/-- A fixed-width smooth bracket and three small scalar budgets imply the
exact integer counting-error hypothesis at the shifted base Wv. -/
theorem linear (A : Set ℕ) (B3 : NtupleCondition A 3) (d W l h v : ℕ)
    (dp : 0<d) (wp : 0<W) (lp : 0<l) (hp : 0<h) (vp : 0<v) (br : Bracket d W l h)
    (bl : Budget (l:ℝ) (density A (l*v)) (density A v))
    (bh : Budget (h:ℝ) (density A (h*v)) (density A v))
    (bw : Budget ((d:ℝ)*W) (density A (W*v)) (density A v)) :
    LinearAt A (W*v) d := by
  have zpos := Nat.mul_pos dp wp
  have left := order_scaled A l (d*W) v lp zpos vp br.lower
  have right := order_scaled A (d*W) h v zpos hp vp br.upper
  have lo : 24*((d:ℝ)*W)≤24*(l:ℝ)+(W:ℝ) := by exact_mod_cast br.lowError
  have hi : 24*(h:ℝ)≤24*((d:ℝ)*W)+(W:ℝ) := by exact_mod_cast br.highError
  have L := mul_le_mul_of_nonneg_right lo (density_pos A v)
  have H := mul_le_mul_of_nonneg_right hi (density_pos A v)
  have U := mul_le_mul_of_nonneg_left (density_bound A B3 v) (Nat.cast_nonneg W : (0:ℝ)≤W)
  have wr : 1≤(W:ℝ) := by exact_mod_cast wp
  obtain ⟨ll,lu⟩ := bl
  obtain ⟨hl,hu⟩ := bh
  obtain ⟨wl,wu⟩ := bw
  rw [Nat.cast_mul] at left right
  have upper : (d:ℝ)*W*density A ((d*W)*v)≤(d:ℝ)*W*density A (W*v)+W := by
    nlinarith only [right,H,U,wr,hu,wl]
  have lower : (d:ℝ)*W*density A (W*v)≤(d:ℝ)*W*density A ((d*W)*v)+W := by
    nlinarith only [left,L,U,wr,ll,wu]
  have vr : (0:ℝ)≤v := Nat.cast_nonneg v
  have RU := mul_le_mul_of_nonneg_right upper vr
  have RL := mul_le_mul_of_nonneg_right lower vr
  have id := count_identity A (d*W) v zpos vp
  rw [Nat.cast_mul] at id
  have base := count_identity A W v wp vp
  have predicted := congrArg (fun x : ℝ => (d:ℝ)*x) base
  unfold LinearAt
  rw [←Nat.mul_assoc d W v]
  constructor
  · exact_mod_cast (show (count A ((d*W)*v):ℝ)≤(d:ℝ)*count A (W*v)+(W:ℝ)*v by
      dsimp only at predicted; nlinarith only [RU,id,predicted])
  · exact_mod_cast (show (d:ℝ)*count A (W*v)≤(count A ((d*W)*v):ℝ)+(W:ℝ)*v by
      dsimp only at predicted; nlinarith only [RL,id,predicted])

end Erdos41.SmoothOrbitBudget
#print axioms Erdos41.SmoothOrbitBudget.dense_iff
#print axioms Erdos41.SmoothOrbitBudget.linear
