import Mathlib

/-!
Moving intervals at a differentiability point.

This is the analytic input to the squarefree-cylinder obstruction in the accompanying
research note. It does not prove Erdős 50. The source is awaiting a pinned kernel check.
-/

open Filter Asymptotics
open scoped Topology

namespace MathFleet.W28

/-- A finite derivative makes the mass of a moving interval negligible relative to a scale
when both endpoints stay within that scale and the interval width is little-o of it. -/
theorem moving_interval_isLittleO
    {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {x d : ℝ}
    {a b h : ι → ℝ}
    (hd : HasDerivAt f d x)
    (hh : Tendsto h l (𝓝 0))
    (ha : (fun i => a i - x) =O[l] h)
    (hb : (fun i => b i - x) =O[l] h)
    (hw : (fun i => b i - a i) =o[l] h) :
    (fun i => f (b i) - f (a i)) =o[l] h := by
  have ha0 : Tendsto (fun i => a i - x) l (𝓝 0) := ha.trans_tendsto hh
  have hb0 : Tendsto (fun i => b i - x) l (𝓝 0) := hb.trans_tendsto hh
  have hat : Tendsto a l (𝓝 x) := by
    simpa only [sub_add_cancel, zero_add] using ha0.add_const x
  have hbt : Tendsto b l (𝓝 x) := by
    simpa only [sub_add_cancel, zero_add] using hb0.add_const x
  have hea := (hd.isLittleO.comp_tendsto hat).trans_isBigO ha
  have heb := (hd.isLittleO.comp_tendsto hbt).trans_isBigO hb
  have hs := (heb.sub hea).add (hw.const_mul_left d)
  refine hs.congr (fun i => ?_) (fun _ => rfl)
  simp only [Function.comp_apply, smul_eq_mul]
  ring

/-- Quotient form of the moving-interval estimate. -/
theorem moving_interval_quotient
    {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {x d : ℝ}
    {a b h : ι → ℝ}
    (hd : HasDerivAt f d x)
    (hh : Tendsto h l (𝓝 0))
    (ha : (fun i => a i - x) =O[l] h)
    (hb : (fun i => b i - x) =O[l] h)
    (hw : (fun i => b i - a i) =o[l] h) :
    Tendsto (fun i => (f (b i) - f (a i)) / h i) l (𝓝 0) :=
  (moving_interval_isLittleO hd hh ha hb hw).tendsto_div_nhds_zero

/-- A fixed positive lower bound on normalized mass in such intervals obstructs every
finite derivative, including a derivative equal to zero. -/
theorem not_hasDerivAt_of_moving_interval_mass
    {ι : Type*} {l : Filter ι} [NeBot l] {f : ℝ → ℝ} {x d c : ℝ}
    {a b h : ι → ℝ}
    (hc : 0 < c)
    (hh : Tendsto h l (𝓝 0))
    (ha : (fun i => a i - x) =O[l] h)
    (hb : (fun i => b i - x) =O[l] h)
    (hw : (fun i => b i - a i) =o[l] h)
    (hmass : ∀ᶠ i in l, c ≤ (f (b i) - f (a i)) / h i) :
    ¬ HasDerivAt f d x := by
  intro hd
  have hlim := moving_interval_quotient hd hh ha hb hw
  have hc0 : c ≤ 0 := ge_of_tendsto hlim hmass
  exact (not_le_of_gt hc) hc0

end MathFleet.W28
