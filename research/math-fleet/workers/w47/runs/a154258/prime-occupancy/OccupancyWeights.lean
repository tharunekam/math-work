module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Filter Asymptotics Finset
open scoped Topology BigOperators

namespace A154258.Occupancy

/-- Linear asymptotics give a uniform lower bound on differences at the
endpoints of each fixed positive proportional interval. -/
theorem proportional_difference (F : ℝ → ℝ) (d a b : ℝ) (hd : 0 < d)
    (ha : 0 < a) (hab : a < b) (h : F ~[atTop] (fun x => x/d)) :
    ∀ᶠ x : ℝ in atTop, (b-a)*x/(2*d) ≤ F (b*x)-F (a*x) := by
  let e := (b-a)/(2*(b+a))
  have hb : 0 < b := ha.trans hab
  have he : 0 < e := div_pos (sub_pos.mpr hab) (mul_pos (by norm_num) (add_pos hb ha))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.isLittleO.bound he)
  filter_upwards [eventually_ge_atTop (max 1 (M/a))] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left ..) hx
  have hxpos : 0 < x := by linarith
  have hma : M ≤ a*x := by
    have hm' := (div_le_iff₀ ha).mp (le_trans (le_max_right ..) hx)
    simpa [mul_comm] using hm'
  have hmb : M ≤ b*x := hma.trans (mul_le_mul_of_nonneg_right hab.le hxpos.le)
  have hA := hM (a*x) hma
  have hB := hM (b*x) hmb
  change ‖F (a*x)-(a*x)/d‖ ≤ e*‖(a*x)/d‖ at hA
  change ‖F (b*x)-(b*x)/d‖ ≤ e*‖(b*x)/d‖ at hB
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (div_pos (mul_pos ha hxpos) hd)] at hA
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (div_pos (mul_pos hb hxpos) hd)] at hB
  have heq : (b-a)*x/(2*d) = b*x/d-a*x/d-(e*(a*x/d)+e*(b*x/d)) := by
    dsimp [e]
    field_simp [hd.ne', (add_pos hb ha).ne']
    ring
  rw [heq]
  linarith [(abs_le.mp hA).2,(abs_le.mp hB).1]

noncomputable def primesThrough (q a : ℕ) (x : ℝ) : Finset ℕ :=
  ((Iic ⌊x⌋₊).filter Nat.Prime).filter fun p => p%q=a

noncomputable def thetaAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ primesThrough q a x, Real.log p

/-- The exact weighted sum occurring in the arithmetic-progression PNT,
as a function equality so that it rewrites under asymptotic equivalence. -/
theorem thetaAP_eq_pnt_sum (q a : ℕ) :
    thetaAP q a = fun x : ℝ =>
      ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, if p % q = a then Real.log p else 0 := by
  funext x
  simp only [thetaAP, primesThrough, Finset.sum_filter]

noncomputable def primeWindow (q a : ℕ) (lo hi : ℝ) : Finset ℕ :=
  primesThrough q a hi \ primesThrough q a lo

theorem mem_primeWindow {q a p : ℕ} {lo hi : ℝ} (hn : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h : p ∈ primeWindow q a lo hi) :
    p.Prime ∧ p%q=a ∧ lo < (p:ℝ) ∧ (p:ℝ) ≤ hi := by
  obtain ⟨hmem,hout⟩ := mem_sdiff.mp h
  obtain ⟨hf,ha⟩ := mem_filter.mp hmem
  obtain ⟨hub,hp⟩ := mem_filter.mp hf
  have hlt : ⌊lo⌋₊ < p := by
    by_contra! hle
    exact hout (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Iic.mpr hle,hp⟩,ha⟩)
  exact ⟨hp,ha,(Nat.floor_lt hn).mp hlt,
    (Nat.le_floor_iff hhi).mp (mem_Iic.mp hub)⟩

theorem weight_le_card (q a : ℕ) (lo hi : ℝ) (hl : 0 ≤ lo) (hle : lo ≤ hi) :
    thetaAP q a hi - thetaAP q a lo ≤ (primeWindow q a lo hi).card*Real.log hi := by
  classical
  have subset : primesThrough q a lo ⊆ primesThrough q a hi := by
    intro p hp
    obtain ⟨hf,ha⟩ := mem_filter.mp hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hm).trans (Nat.floor_le_floor hle)),hp'⟩,ha⟩
  calc
    thetaAP q a hi - thetaAP q a lo =
        ∑ p ∈ primeWindow q a lo hi, Real.log p := (sum_sdiff_eq_sub subset).symm
    _ ≤ ∑ _p ∈ primeWindow q a lo hi, Real.log hi := by
      apply sum_le_sum
      intro p hp
      have props := mem_primeWindow hl (hl.trans hle) hp
      exact Real.log_le_log (Nat.cast_pos.mpr props.1.pos) props.2.2.2
    _ = _ := by simp [nsmul_eq_mul]

theorem prime_window_lower (q a : ℕ) (hq : 0 < q) (u v : ℝ) (hu : 0 < u)
    (huv : u<v) (h : thetaAP q a ~[atTop] (fun x => x/(q.totient:ℝ))) :
    ∀ᶠ x : ℝ in atTop, (v-u)*x/(2*(q.totient:ℝ)) ≤
      (primeWindow q a (u*x) (v*x)).card*Real.log (v*x) := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  filter_upwards [proportional_difference _ _ _ _ hp hu huv h,eventually_gt_atTop (0:ℝ)] with x hx hpos
  exact hx.trans (weight_le_card q a _ _ (mul_nonneg hu.le hpos.le)
    (mul_le_mul_of_nonneg_right huv.le hpos.le))

end A154258.Occupancy

#print axioms A154258.Occupancy.proportional_difference
#print axioms A154258.Occupancy.mem_primeWindow
#print axioms A154258.Occupancy.weight_le_card
#print axioms A154258.Occupancy.prime_window_lower
