import QueueHoldingTilt
import QueueProductDisk

noncomputable section
namespace WastlundQueueTiltedZeroFree
open WastlundQueueHoldingProducts WastlundQueueHoldingTilt WastlundQueueProductDisk

theorem tiltedMass_pos (x : ℝ) (hx : x < 1) (ps : List Atom) (hs : ∀ p ∈ ps, admissible p) :
    0 ≤ ((ps.map (tilt x)).map Atom.weight).sum ∧
    (0 < (ps.map Atom.weight).sum → 0 < ((ps.map (tilt x)).map Atom.weight).sum) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hs p (by simp)
    obtain ⟨h₀,h₁⟩ := ih (fun q hq => hs q (by simp [hq]))
    have hf := factor_positive x hx p.scales hp.2
    have hw := mul_nonneg hp.1 hf.le
    simp only [List.map_cons,List.sum_cons,tilt]
    refine ⟨add_nonneg hw h₀, ?_⟩
    intro h
    by_cases hz : p.weight = 0
    · have ht : 0 < (ps.map Atom.weight).sum := by simpa only [hz,zero_add] using h
      simpa only [hz,zero_mul,zero_add] using h₁ ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp.1 (Ne.symm hz)) hf) h₀

/-- Uniform nonvanishing in a disk about *every* negative or subunit real
center. No atom size or mean assumption is made beyond positive total mass. -/
theorem nonzero {x : ℝ} (hx : x < 1) (v : ℂ) (ps : List Atom) (L : ℕ)
    (hs : ∀ p ∈ ps, admissible p ∧ p.scales.length ≤ L)
    (hmass : 0 < (ps.map Atom.weight).sum) (hv : 2*(L:ℝ)*‖v‖ < 1) :
    eval ((x:ℂ)+(1-(x:ℂ))*v) ps ≠ 0 := by
  let qs := ps.map (tilt x)
  have hg := fun p hp => (hs p hp).1
  have hm : 0 < (qs.map Atom.weight).sum := (tiltedMass_pos x hx ps hg).2 hmass
  have hb (q : Atom) (hq : q ∈ qs) :
      0 ≤ q.weight ∧ ‖product v q.scales-1‖ ≤ 2*(L:ℝ)*‖v‖ := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hgood,hlen⟩ := admissible_tilt hx p (hs p hp).1
    have hh : (((tilt x p).scales.length:ℕ):ℝ) ≤ L := by exact_mod_cast hlen.le.trans (hs p hp).2
    have hl := mul_le_mul_of_nonneg_right hh (norm_nonneg v)
    exact ⟨hgood.1,(deviation _ v hgood.2 (by linarith)).trans (by linarith)⟩
  rw [eval_shift x hx v ps hg]
  intro h
  have e := mixDeviation v qs (2*(L:ℝ)*‖v‖) hb
  change eval v qs = 0 at h
  rw [h,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at e
  exact (not_le_of_gt (by simpa only [mul_one] using
    (mul_lt_mul_of_pos_left hv hm))) e

end WastlundQueueTiltedZeroFree
