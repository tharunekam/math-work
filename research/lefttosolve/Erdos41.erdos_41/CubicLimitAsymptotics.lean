module

prelude
public import CubicLimitBins
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Erdos41.CubicLimitAsymptotics
open Filter CubicLimitPacking CubicLimitBins
open scoped Topology

def CubeLimit (A : Set ℕ) (c : ℝ) :=
  Tendsto (fun n : ℕ => ((prefix A (n^3)).card : ℝ)/(n:ℝ)) atTop (𝓝 c)

theorem dilate {A : Set ℕ} {c : ℝ} (h : CubeLimit A c) (d : ℕ) (hd : 0<d) :
    Tendsto (fun n : ℕ => ((prefix A ((d*n)^3)).card:ℝ)/(n:ℝ)) atTop (𝓝 (c*(d:ℝ))) := by
  have hdilation : Tendsto (fun n : ℕ => d*n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact le_trans hn (by simpa using (Nat.mul_le_mul_right n (show 1≤d by omega)))
  have t := (h.comp hdilation).mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => (d:ℝ)) atTop (𝓝 (d:ℝ)))
  apply t.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change ((prefix A ((d*n)^3)).card:ℝ)/((d*n:ℕ):ℝ)*(d:ℝ)=_
  have rd : (d:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hd
  have rn : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  push_cast
  field_simp [rd,rn] <;> ring

def CubeTangent (A : Set ℕ) (c : ℝ) (F : Filter ℕ) :=
  ∀ d : ℕ, 0<d →
    Tendsto (fun v : ℕ => ((prefix A ((d*v)^3)).card:ℝ)/(v:ℝ)) F (𝓝 (c*(d:ℝ)))

theorem eventually_many_of_tangent {A : Set ℕ} {c : ℝ} {F : Filter ℕ}
    (cofinal : F≤atTop) (lim : CubeTangent A c F)
    (P u h : ℕ) (p : 0<P) (u0 : 0<u) (h0 : 0<h) (cp : 1<c*(P:ℝ)) :
    ∀ᶠ v : ℕ in F, v*h≤(block A ((u*P*v)^3) (((u+h)*P*v)^3)).card := by
  let X (v : ℕ) := (prefix A (((u+h)*P*v)^3)).card
  let Y (v : ℕ) := (prefix A ((u*P*v)^3)).card
  have upper := lim ((u+h)*P) (Nat.mul_pos (by omega) p)
  have lower := lim (u*P) (Nat.mul_pos u0 p)
  have sep : (h:ℝ)<c*((((u+h)*P:ℕ):ℝ))-c*(((u*P:ℕ):ℝ)) := by
    push_cast
    have hr : (0:ℝ)<h := by exact_mod_cast h0
    nlinarith [mul_pos (sub_pos.mpr cp) hr]
  have frequent : ∀ᶠ v : ℕ in F, (h:ℝ)<(X v:ℝ)/(v:ℝ)-(Y v:ℝ)/(v:ℝ) :=
    (upper.sub lower).eventually (Ioi_mem_nhds sep)
  filter_upwards [frequent,Filter.Eventually.filter_mono cofinal (eventually_ge_atTop (1:ℕ))] with v hv one
  have vr : 0<(v:ℝ) := by exact_mod_cast (show 0<v by omega)
  rw [←sub_div,lt_div_iff₀ vr] at hv
  have hn : v*h+Y v≤X v := by
    exact_mod_cast (show (v:ℝ)*(h:ℝ)+(Y v:ℝ)≤(X v:ℝ) by linarith)
  have ends : (u*P*v)^3≤((u+h)*P*v)^3 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right v (Nat.mul_le_mul_right P (by omega : u≤u+h))) 3
  rw [card_block A _ _ ends]
  change v*h≤X v-Y v
  omega

theorem eventually_many {A : Set ℕ} {c : ℝ} (lim : CubeLimit A c)
    (P u h : ℕ) (p : 0<P) (u0 : 0<u) (h0 : 0<h) (cp : 1<c*(P:ℝ)) :
    ∀ᶠ v : ℕ in atTop, v*h≤(block A ((u*P*v)^3) (((u+h)*P*v)^3)).card :=
  eventually_many_of_tangent le_rfl (dilate lim) P u h p u0 h0 cp

theorem uniform_eventual {F : Filter ℕ} (N : ℕ) (Q : ℕ→ℕ→Prop)
    (h : ∀i<N,∀ᶠ v : ℕ in F, Q i v) :
    ∀ᶠ v : ℕ in F, ∀i<N,Q i v := by
  induction N with
  | zero => exact Filter.Eventually.of_forall (fun _ _ e => False.elim (by omega))
  | succ n ih =>
    have first := ih (fun i hi => h i (by omega))
    filter_upwards [first,h n (by omega)] with v rest last
    intro i hi
    by_cases eq : i=n
    · simpa only [eq] using last
    · exact rest i (by omega)
private theorem scale_cube (b B P v : ℕ) :
    b*(B*P*v)^3=(b*B^3)*(P*v)^3 := by ring

private theorem cube_factor (u P v : ℕ) : (u*P*v)^3=u^3*(P*v)^3 := by ring

theorem dense_cells_of_tangent {A : Set ℕ} {c : ℝ} {F : Filter ℕ} (cofinal : F≤atTop)
    (lim : CubeTangent A c F) (P L : ℕ)
    (p : 0<P) (cp : 1<c*(P:ℝ)) :
    ∀ᶠ v : ℕ in F, ∀k<L,∀b,8^k≤b → b<5*8^k →
      amount L v k≤(block A (b*(108*4^L*P*v)^3) ((b+1)*(108*4^L*P*v)^3)).card := by
  apply uniform_eventual
  intro k hk
  let Q (b v : ℕ) := 8^k≤b →
    amount L v k≤(block A (b*(108*4^L*P*v)^3) ((b+1)*(108*4^L*P*v)^3)).card
  have all : ∀ᶠ v : ℕ in F, ∀b<5*8^k,Q b v := by
    apply uniform_eventual
    intro b hb
    by_cases lo : 8^k≤b
    · obtain ⟨u,u0,left,right⟩ := CubicLimitCells.shell_cube L k b hk
        (show 0<b from lt_of_lt_of_le (Nat.pow_pos (by decide)) lo) (by omega)
      have h0 : 0<(4:ℕ)^(L-k) := Nat.pow_pos (by decide)
      filter_upwards [eventually_many_of_tangent cofinal lim P u (4^(L-k)) p u0 h0 cp] with v many
      intro _
      have e₁ : b*(108*4^L*P*v)^3≤(u*P*v)^3 := by
        rw [scale_cube,cube_factor]
        exact Nat.mul_le_mul_right ((P*v)^3) left
      have e₂ : ((u+4^(L-k))*P*v)^3≤(b+1)*(108*4^L*P*v)^3 := by
        rw [scale_cube,cube_factor]
        exact Nat.mul_le_mul_right ((P*v)^3) right
      exact many.trans (Finset.card_le_card (block_mono A _ _ _ _ e₁ e₂))
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (lo h))
  filter_upwards [all] with v hv
  intro b lo hi
  exact hv b hi lo

theorem dense_cells {A : Set ℕ} {c : ℝ} (lim : CubeLimit A c) (P L : ℕ)
    (p : 0<P) (cp : 1<c*(P:ℝ)) :
    ∀ᶠ v : ℕ in atTop, ∀k<L,∀b,8^k≤b → b<5*8^k →
      amount L v k≤(block A (b*(108*4^L*P*v)^3) ((b+1)*(108*4^L*P*v)^3)).card :=
  dense_cells_of_tangent le_rfl (dilate lim) P L p cp

end Erdos41.CubicLimitAsymptotics
#print axioms Erdos41.CubicLimitAsymptotics.dense_cells_of_tangent
#print axioms Erdos41.CubicLimitAsymptotics.eventually_many
#print axioms Erdos41.CubicLimitAsymptotics.dense_cells
