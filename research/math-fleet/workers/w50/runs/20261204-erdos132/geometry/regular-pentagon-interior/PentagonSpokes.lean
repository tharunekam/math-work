import Mathlib

namespace Erdos132.PentagonSpokes

def spoke (r t : ℝ) : ℝ := 1 + r ^ 2 - t * r

theorem subtraction {r s a b c d : ℝ}
    (h₁ : spoke r a = spoke s c) (h₂ : spoke r b = spoke s d) :
    (a-b)*r = (c-d)*s := by
  unfold spoke at h₁ h₂
  linear_combination h₂ - h₁

theorem scaled_matches {r k a c : ℝ} (hr : r ≠ 0)
    (h : spoke r a = spoke (k*r) c) :
    (1-k^2)*r = a-k*c := by
  unfold spoke at h
  have z : ((1-k^2)*r - (a-k*c))*r = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right hr)

theorem two_spokes_determine_scale {r s a b c d : ℝ}
    (h₁ : spoke r a = spoke s c) (h₂ : spoke r b = spoke s d)
    (hn : c ≠ d) : s = ((a-b)/(c-d))*r := by
  have h := subtraction h₁ h₂
  field_simp [sub_ne_zero.mpr hn]
  linear_combination -h

theorem signed_radius_recovery {r k a c : ℝ} (hr : r ≠ 0)
    (h : spoke r a = spoke (k*r) c) (hk : 1-k^2 ≠ 0) :
    r = (a-k*c)/(1-k^2) := by
  apply (eq_div_iff hk).2
  linear_combination scaled_matches hr h

theorem one_known_spoke {r t L : ℝ} (h : spoke r t = L) :
    r^2-t*r+(1-L) = 0 := by
  unfold spoke at h
  linear_combination h

/-- Count an incidence family by summing first over colors and then over blocks. -/
theorem six_color_triple_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (blocks : Finset α) (colors : Finset β) (marks : α → Finset β)
    (hc : colors.card ≤ 6)
    (hm : ∀ i ∈ blocks, marks i ⊆ colors)
    (ht : ∀ i ∈ blocks, (marks i).card = 3)
    (hd : ∀ j ∈ colors, (blocks.filter (fun i => j ∈ marks i)).card ≤ 2) :
    blocks.card ≤ 4 := by
  classical
  have row (i : α) (hi : i ∈ blocks) :
      (∑ j ∈ colors, (if j ∈ marks i then 1 else 0 : ℕ)) = 3 := by
    rw [← Finset.sum_filter]
    have hset : colors.filter (fun j => j ∈ marks i) = marks i := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hm i hi h,h⟩⟩
    simp [hset, ht i hi]
  have col (j : β) (hj : j ∈ colors) :
      (∑ i ∈ blocks, (if j ∈ marks i then 1 else 0 : ℕ)) ≤ 2 := by
    rw [← Finset.sum_filter]
    simpa using hd j hj
  have count : blocks.card * 3 ≤ colors.card * 2 := calc
    blocks.card * 3 = ∑ i ∈ blocks, (3 : ℕ) := by simp
    _ = ∑ i ∈ blocks, ∑ j ∈ colors, (if j ∈ marks i then 1 else 0 : ℕ) :=
      Finset.sum_congr rfl fun i hi => (row i hi).symm
    _ = ∑ j ∈ colors, ∑ i ∈ blocks, (if j ∈ marks i then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ ≤ ∑ j ∈ colors, (2 : ℕ) := Finset.sum_le_sum col
    _ = colors.card * 2 := by simp
  omega

#print axioms scaled_matches
#print axioms signed_radius_recovery
#print axioms six_color_triple_bound

end Erdos132.PentagonSpokes
