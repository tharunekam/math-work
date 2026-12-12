import Mathlib

namespace Erdos552

/-- Projection onto the two partner vertices is injective if distinct
    vertices have at most one common neighbor.  Triples are represented
    with a fixed order of the two partner vertices. -/
theorem triangle_partner_projection {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (s : Finset (V × V × V))
    (t : Finset (V × V))
    (hpair : ∀ a b c e : V, b ≠ c → adj a b → adj a c →
      adj e b → adj e c → a = e)
    (htri : ∀ x ∈ s, x.2.1 ≠ x.2.2 ∧ adj x.1 x.2.1 ∧
      adj x.1 x.2.2 ∧ x.2 ∈ t) :
    s.card ≤ t.card := by
  classical
  have hinj : Set.InjOn (fun x : V × V × V => x.2) (↑s : Set (V × V × V)) := by
    intro x hx y hy heq
    change x.2 = y.2 at heq
    have h1 := htri x hx
    have h2 := htri y hy
    have h3 : adj y.1 x.2.1 := by rw [heq]; exact h2.2.1
    have h4 : adj y.1 x.2.2 := by rw [heq]; exact h2.2.2.1
    exact Prod.ext (hpair x.1 x.2.1 x.2.2 y.1 h1.1 h1.2.1 h1.2.2.1 h3 h4) heq
  have hsub : s.image (fun x : V × V × V => x.2) ⊆ t := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (htri x hx).2.2.2
  calc
    s.card = (s.image (fun x : V × V × V => x.2)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ t.card := Finset.card_le_card hsub

/-- The two independent incidence bounds obtained by charging each
    triangle through the first set to its two other vertices. -/
theorem triangle_partner_two_budgets
    (a qs qt et : ℕ) (hs : qs = 2 * a)
    (ht : 4 * a ≤ qt) (he : a ≤ et) :
    qs ≤ 2 * et ∧ 2 * qs ≤ qt := by omega

/-- Allowing triangles with two or three vertices in the first set. -/
theorem triangle_partner_general_cut
    (a0 a1 a2 a3 qs es et : ℕ)
    (hs : qs = 2 * (a1 + 2 * a2 + 3 * a3))
    (he : es = a2 + 3 * a3) (ht : a1 + 3 * a0 ≤ et) :
    qs ≤ 2 * et + 4 * es := by omega

theorem triangle_partner_regular_gap (d M : ℝ)
    (hd : 200 ≤ d) (hM : 0 ≤ M) (hM2 : M^2 ≤ (5/2)*d)
    (hcap : (3/50)*d ≤ d/25 + (4/25)*M) : False := by
  have hm : d/8 ≤ M := by linarith
  have hp : 0 ≤ (M-d/8)*(M+d/8) :=
    mul_nonneg (sub_nonneg.mpr hm) (by linarith)
  have hq : 0 ≤ d*(d-200) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem triangle_partner_small_exception (d e : ℝ)
    (hd : 2000 ≤ d) (he : e*d ≤ 60) :
    e ≤ 3/100 := by
  by_contra! h
  have hp : 0 < (e-3/100)*d :=
    mul_pos (sub_pos.mpr h) (by linarith)
  nlinarith

theorem triangle_partner_small_norm (d M : ℝ)
    (hd : 2000 ≤ d) (hM : 0 ≤ M) (hM2 : M^2 ≤ (5/2)*d) :
    M ≤ d/25 := by
  by_contra! h
  have hp : 0 < (M-d/25)*(M+d/25) :=
    mul_pos (sub_pos.mpr h) (by linarith)
  have hq : 0 ≤ d*(d-2000) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem triangle_partner_irregular_gap (d t M : ℝ)
    (hd : 2000 ≤ d) (ht0 : 0 ≤ t) (ht : t ≤ 43/100)
    (hM0 : 0 ≤ M) (hM : M ≤ d/25)
    (hcap : (57/100)*(37/100)*d ≤ t^2*(d+1)+M*t) : False := by
  have ht2 : t^2 ≤ (43/100 : ℝ)^2 := by
    have hp : 0 ≤ (43/100-t)*(43/100+t) :=
      mul_nonneg (sub_nonneg.mpr ht) (by linarith)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right ht2 (show 0 ≤ d+1 by linarith)
  have h2 : M*t ≤ (d/25)*(43/100) :=
    mul_le_mul hM ht ht0 (by linarith)
  nlinarith

end Erdos552

#print axioms Erdos552.triangle_partner_projection
#print axioms Erdos552.triangle_partner_two_budgets
#print axioms Erdos552.triangle_partner_general_cut
#print axioms Erdos552.triangle_partner_regular_gap
#print axioms Erdos552.triangle_partner_small_exception
#print axioms Erdos552.triangle_partner_small_norm
#print axioms Erdos552.triangle_partner_irregular_gap
