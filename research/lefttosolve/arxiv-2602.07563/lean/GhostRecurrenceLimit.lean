import Mathlib

noncomputable section

open Filter Set
open scoped Topology

namespace WastlundGhostRecurrenceLimit

def scaled (d : ℕ) (X : ℝ → ℂ) (h : ℝ) : ℂ := (h^d)⁻¹ • X h

/-- A new ghost adds one power of the rate; an ordinary winner preserves
the existing order. This passes the exact two race fractions to the limit. -/
theorem succLimit (d : ℕ) (G U V : ℝ → ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (u v : ℂ) (rel : ∀ h, 0 < h → G h = (h/(r+h)) • U h + (s/(s+h)) • V h)
    (hu : Tendsto (scaled d U) (𝓝[>] 0) (𝓝 u))
    (hv : Tendsto (scaled (d+1) V) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (scaled (d+1) G) (𝓝[>] 0) (𝓝 (r⁻¹ • u + v)) := by
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hplus (a : ℝ) : Tendsto (fun h : ℝ => a+h) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add h0
  have hl := (hplus r).inv₀ hr.ne'
  have ht : Tendsto (fun h : ℝ => s/(s+h)) (𝓝[>] 0) (𝓝 1) := by
    have hx := (tendsto_const_nhds (x := s)).div (hplus s) hs.ne'
    change Tendsto (fun h : ℝ => s/(s+h)) (𝓝[>] 0) (𝓝 (s/s)) at hx
    rwa [div_self hs.ne'] at hx
  have rhs : Tendsto (fun h => (r+h)⁻¹ • scaled d U h + (s/(s+h)) • scaled (d+1) V h)
      (𝓝[>] 0) (𝓝 (r⁻¹ • u + v)) := by
    simpa using (hl.smul hu).add (ht.smul hv)
  apply rhs.congr'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp] with h hh
  unfold scaled
  rw [rel h hh, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    field_simp [hh.ne', (add_pos hr hh).ne', pow_succ] <;> ring
  · congr 1
    ring

/-- At d=0 only an ordinary winner contributes; this handles the terminal
square without dividing by m-k. -/
theorem zeroLimit (G V : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (v : ℂ)
    (rel : ∀ h, 0 < h → G h = (s/(s+h)) • V h)
    (hv : Tendsto V (𝓝[>] 0) (𝓝 v)) : Tendsto G (𝓝[>] 0) (𝓝 v) := by
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hplus : Tendsto (fun h : ℝ => s+h) (𝓝[>] 0) (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add h0
  have ht : Tendsto (fun h : ℝ => s/(s+h)) (𝓝[>] 0) (𝓝 1) := by
    have hx := (tendsto_const_nhds (x := s)).div hplus hs.ne'
    change Tendsto (fun h : ℝ => s/(s+h)) (𝓝[>] 0) (𝓝 (s/s)) at hx
    rwa [div_self hs.ne'] at hx
  have h : Tendsto (fun x => (s/(s+x)) • V x) (𝓝[>] 0) (𝓝 v) := by simpa using ht.smul hv
  apply h.congr'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  exact hp.mono fun x hx => (rel x hx).symm

theorem raceCleared {r : ℝ} (hr : 0 < r) {f a b : ℂ}
    (h : f = r⁻¹ • a + b) : (r : ℂ)*f = a+(r:ℂ)*b := by
  rw [h, Complex.real_smul, Complex.ofReal_inv, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0), one_mul]

/-- Eliminate the two mixed truncated coefficients from the interior row. -/
theorem interior (r q t z f a b g j l : ℂ) (hr : r*f=a+r*b)
    (h₁ : q*a=q*g+t*z*f) (h₂ : q*b=q*j+(t+1)*z*l) :
    (r*q-t*z)*f = q*g + ((t+1)*r*z*l+r*q*j) := by
  linear_combination q*hr+h₁+r*h₂

theorem exterior (r q t z f a g : ℂ) (hr : r*f=a) (he : q*a=q*g+t*z*f) :
    (r*q-t*z)*f=q*g := by linear_combination q*hr+he

end WastlundGhostRecurrenceLimit
