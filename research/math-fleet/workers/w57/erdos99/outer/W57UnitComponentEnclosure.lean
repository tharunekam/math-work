import W57UnitComponentBarrier

open Set Metric
open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

/-- Every disk containing a union of unit components has macroscopic radius if the
diameter hull is covered. The centers of the two enclosing disks are independent. -/
theorem component_enclosingRadius_of_barrier {P : ι → ℂ} {D R b ρ : ℝ} {o c : ℂ}
    (S : Finset ι) (hS : S.Nonempty)
    (hfar : ∀ p ∈ S, ∀ q ∉ S, ∃ i ∈ S, ∃ j ∉ S, D < dist (P i+(P q-P p)) (P j))
    (hρ : 0 < ρ) (hencl : ∀ i, dist (P i) o ≤ R)
    (hcomp : ∀ i ∈ S, dist (P i) c ≤ b)
    (hcover : ∀ a : ℂ, (∀ i, dist a (P i) ≤ D) → ∃ i, dist a (P i) < ρ) :
    D-R-2*ρ < b := by
  classical
  by_contra! hb
  let σ : ℝ := if 0 ≤ o.re-c.re then 1 else -1
  have hsign : |σ| = 1 := by dsimp [σ]; split <;> norm_num
  let v : ℂ := ((σ*ρ : ℝ) : ℂ)
  have hv : ‖v‖ = ρ := by
    rw [show ‖v‖ = |σ*ρ| by exact (Complex.norm_real _).trans (Real.norm_eq_abs _),
      abs_mul,hsign,abs_of_pos hρ,one_mul]
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image S (fun i => σ*(P i).re) hS
  let a := o+(P p-c)+v
  have ha : dist a o ≤ b+ρ := by
    have ht := norm_add_le (P p-c) v
    rw [hv] at ht
    rw [dist_eq_norm,show a-o = (P p-c)+v by dsimp [a]; abel]
    have hpc := hcomp p hp
    rw [dist_eq_norm] at hpc
    linarith only [ht,hpc]
  obtain ⟨q,hq⟩ := hcover a (by
    intro i
    have ht := dist_triangle a o (P i)
    rw [dist_comm o (P i)] at ht
    linarith only [ht,ha,hencl i,hb,hρ])
  have hqS : q ∈ S := by
    by_contra hn
    obtain ⟨i,hi,j,_,hfar⟩ := hfar p hp q hn
    have he : P i+(P q-P p)-o = (P i-c)+v+(P q-a) := by dsimp [a]; abel
    have h₁ := norm_add_le (P i-c) v
    have h₂ := norm_add_le ((P i-c)+v) (P q-a)
    rw [hv] at h₁
    have h₃ := hcomp i hi
    rw [dist_eq_norm] at h₃
    have h₄ : ‖P q-a‖ < ρ := by simpa only [← dist_eq_norm,dist_comm (P q) a] using hq
    have ht := dist_triangle (P i+(P q-P p)) o (P j)
    rw [dist_eq_norm (P i+(P q-P p)) o,he,dist_comm o (P j)] at ht
    linarith only [hfar,ht,h₁,h₂,h₃,h₄,hencl j,hb]
  have hm := hmax q hqS
  have hreal := Complex.abs_re_le_norm (a-P q)
  rw [← dist_eq_norm, Complex.sub_re] at hreal
  have habs := abs_lt.mp (hreal.trans_lt hq)
  have hare : a.re = o.re + ((P p).re-c.re) + σ*ρ := by
    simp only [a,v,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  by_cases hsg : 0 ≤ o.re-c.re
  · simp only [σ,if_pos hsg,one_mul] at hm hare
    linarith only [hsg,hm,hare,habs.2]
  · simp only [σ,if_neg hsg,neg_one_mul] at hm hare
    linarith only [hsg,hm,hare,habs.1]

/-- The radius bound applies to unit-contact-maximizing placements. -/
theorem component_enclosingRadius_of_cover {P : ι → ℂ} {D R b ρ : ℝ} {o c : ℂ}
    (hM : UnitMaximal P D) (S : Finset ι) (hS : S.Nonempty)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (hρ : 0 < ρ) (hencl : ∀ i, dist (P i) o ≤ R)
    (hcomp : ∀ i ∈ S, dist (P i) c ≤ b)
    (hcover : ∀ a : ℂ, (∀ i, dist a (P i) ≤ D) → ∃ i, dist a (P i) < ρ) :
    D-R-2*ρ < b :=
  component_enclosingRadius_of_barrier S hS
    (fun _ hp _ hq => exists_far_across_translate hM S hcut hp hq) hρ hencl hcomp hcover

#print axioms component_enclosingRadius_of_barrier
#print axioms component_enclosingRadius_of_cover

end W57.ActiveConnectivity
