import Mathlib

/-! Interfaces for RETAINED-DIAMETER-DIRECTED-CIRCULATION.md.
These are the reachability-cut signs, finite strict-negative window,
and coordinate midpoint estimate. The optimizer pruning theorem itself
is not asserted in this module. -/

namespace W57.DirectedCirculation

def Mixed {α : Type*} (U G : α → α → Prop) (h : α → ℝ) (x z : α) : Prop :=
  (U x z ∧ h z < h x) ∨ (G x z ∧ h x ≤ h z)

/-- A descending-contact-closed reachable set has no descending crossing unit arc. -/
theorem unit_cross_sign {α : Type*} {U G : α → α → Prop}
    {h : α → ℝ} {p x z : α}
    (hx : Relation.ReflTransGen (Mixed U G h) p x)
    (hz : ¬ Relation.ReflTransGen (Mixed U G h) p z)
    (hu : U x z) : h x ≤ h z := by
  by_contra! hh
  exact hz (Relation.ReflTransGen.tail hx (Or.inl ⟨hu, hh⟩))

/-- All crossing retained diameter arcs strictly descend. Equal projections
are included in the forbidden ascending closure. -/
theorem diameter_cross_sign {α : Type*} {U G : α → α → Prop}
    {h : α → ℝ} {p x z : α}
    (hx : Relation.ReflTransGen (Mixed U G h) p x)
    (hz : ¬ Relation.ReflTransGen (Mixed U G h) p z)
    (hg : G x z) : h z < h x := by
  by_contra! hh
  exact hz (Relation.ReflTransGen.tail hx (Or.inr ⟨hg, hh⟩))

/-- A sufficiently small nonnegative coefficient preserves all prior strict
negatives on a finite index set, even with arbitrary new derivative signs. -/
theorem finite_negative_window {ι : Type*} (a b : ι → ℝ) (s : Finset ι) :
    (∀ i ∈ s, a i < 0) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      ∀ i ∈ s, a i + ε * b i < 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨1, by norm_num, ?_⟩
      simp
  | @insert i s hi ih =>
      intro ha
      have hai : a i < 0 := ha i (Finset.mem_insert_self i s)
      obtain ⟨δ, hδ, hδall⟩ :=
        ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      let η : ℝ := -a i / (2 * (|b i| + 1))
      have hη : 0 < η := by
        dsimp [η]
        exact div_pos (neg_pos.mpr hai) (by positivity)
      refine ⟨min δ η, lt_min hδ hη, ?_⟩
      intro ε he0 he j hj
      rcases Finset.mem_insert.mp hj with hj' | hj'
      · subst j
        have heη : ε ≤ η := he.trans (min_le_right δ η)
        have hb : b i ≤ |b i| + 1 := by linarith only [le_abs_self (b i)]
        have hp : ε * b i ≤ η * (|b i| + 1) :=
          (mul_le_mul_of_nonneg_left hb he0).trans
            (mul_le_mul_of_nonneg_right heη (by positivity))
        have hηeq : η * (|b i| + 1) = -a i / 2 := by
          dsimp [η]
          have hne : |b i| + 1 ≠ 0 := ne_of_gt (by positivity)
          field_simp [hne] <;> ring
        linarith only [hp, hηeq, hai]
      · exact hδall ε he0 (he.trans (min_le_left δ η)) j hj'

/-- Two diameter-separated sites in a disk of radius D, with nondecreasing
first coordinates, have their lower coordinate at most sqrt(3) D / 2.
Coordinates use the disk center as origin and the projection as first axis. -/
theorem midpoint_projection {D x₁ x₂ z₁ z₂ : ℝ}
    (hD : 0 ≤ D)
    (hx : x₁^2 + x₂^2 ≤ D^2)
    (hz : z₁^2 + z₂^2 ≤ D^2)
    (hd : (x₁-z₁)^2 + (x₂-z₂)^2 = D^2)
    (ho : x₁ ≤ z₁) :
    x₁ ≤ Real.sqrt 3 * D / 2 := by
  have hm : (x₁+z₁)^2 ≤ 3*D^2 := by
    nlinarith only [hx, hz, hd, sq_nonneg (x₂+z₂)]
  have hn : 0 ≤ Real.sqrt 3 * D := mul_nonneg (Real.sqrt_nonneg _) hD
  have hs : (Real.sqrt 3 * D)^2 = 3*D^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  have hmid : x₁+z₁ ≤ Real.sqrt 3 * D := by
    by_contra! hh
    have hp : 0 < (x₁+z₁ - Real.sqrt 3*D)*(x₁+z₁+Real.sqrt 3*D) :=
      mul_pos (sub_pos.mpr hh) (by linarith only [hh,hn])
    nlinarith only [hm, hs, hp]
  linarith only [hmid, ho]

end W57.DirectedCirculation
