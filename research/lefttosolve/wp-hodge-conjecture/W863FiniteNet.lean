import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Finite barycentric coordinates on a compact metric space from a half-radius
net. Positive coordinates are precisely the centers of the open balls
containing the point. -/

namespace W863FiniteNet

open Set Metric
open scoped BigOperators

variable {E : Type*} [PseudoMetricSpace E]

structure Net (X : Set E) (δ : ℝ) where
  centers : Finset E
  inside : (centers : Set E) ⊆ X
  near : ∀ x ∈ X, ∃ a ∈ centers, dist x a < δ / 2

/-- Compactness selects the centers from X, so this includes the empty case. -/
theorem exists_net {X : Set E} (compact : IsCompact X) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Net X δ) := by
  obtain ⟨C, inside, cover⟩ := compact.elim_nhds_subcover (fun x => ball x (δ / 2))
    (fun _ _ => ball_mem_nhds _ (half_pos hδ))
  refine ⟨⟨C, fun _ ha => inside _ ha, ?_⟩⟩
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp (cover hx)
  obtain ⟨hC, hball⟩ := mem_iUnion.mp ha
  exact ⟨a, hC, hball⟩

namespace Net

variable {X : Set E} {δ : ℝ} (P : Net X δ)

theorem centers_nonempty_iff : P.centers.Nonempty ↔ X.Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, P.inside ha⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha, _⟩ := P.near x hx
    exact ⟨a, ha⟩

noncomputable def tent (δ : ℝ) (x a : E) : ℝ := max 0 (δ - dist x a)

theorem tent_pos_iff (δ : ℝ) (x a : E) : 0 < tent δ x a ↔ dist x a < δ := by
  simp [tent]

noncomputable def mass (x : X) : ℝ := ∑ i : ↥P.centers, tent δ x.val i.val

theorem mass_pos (hδ : 0 < δ) (x : X) : 0 < P.mass x := by
  obtain ⟨a, ha, hnear⟩ := P.near x.val x.property
  let i : ↥P.centers := ⟨a, ha⟩
  have pos : 0 < tent δ x.val i.val := (tent_pos_iff _ _ _).mpr (hnear.trans (half_lt_self hδ))
  exact pos.trans_le (Finset.single_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset ↥P.centers)) =>
      (le_max_left 0 (δ - dist x.val b.val) : 0 ≤ tent δ x.val b.val))
    (Finset.mem_univ i))

theorem continuous_mass : Continuous P.mass := by
  unfold mass tent
  fun_prop

/-- Normalized nonnegative tents form a continuous map to a single finite
standard simplex. No positive lower bound on the density is chosen. -/
noncomputable def coordinates (hδ : 0 < δ) : C(X, _root_.stdSimplex ℝ ↥P.centers) where
  toFun x := ⟨fun i => tent δ x.val i.val / P.mass x,
    fun i => div_nonneg (le_max_left _ _) (P.mass_pos hδ x).le, by
      rw [← Finset.sum_div]
      exact div_self (P.mass_pos hδ x).ne'⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.div _ P.continuous_mass (fun x => (P.mass_pos hδ x).ne')
    unfold tent
    fun_prop

theorem coordinates_pos_iff (hδ : 0 < δ) (x : X) (i : ↥P.centers) :
    0 < (P.coordinates hδ x).val i ↔ dist x.val i.val < δ := by
  change 0 < tent δ x.val i.val / P.mass x ↔ _
  rw [lt_div_iff₀ (P.mass_pos hδ x), zero_mul, tent_pos_iff]

/-- Every pair in the active face has distance strictly smaller than twice
the radius, by the common point x in the two open balls. -/
theorem pair_dist_lt (hδ : 0 < δ) (x : X) (i j : ↥P.centers)
    (hi : 0 < (P.coordinates hδ x).val i) (hj : 0 < (P.coordinates hδ x).val j) :
    dist i.val j.val < 2 * δ := by
  have di := (P.coordinates_pos_iff hδ x i).mp hi
  have dj := (P.coordinates_pos_iff hδ x j).mp hj
  rw [dist_comm x.val i.val] at di
  calc
    _ ≤ dist i.val x.val + dist x.val j.val := dist_triangle _ _ _
    _ < δ + δ := add_lt_add di dj
    _ = _ := by linarith

end Net

/-- Choose a center within half the radius for every point of a nonempty set. -/
theorem quantizer {X : Set E} {δ : ℝ}
    (P : Net X δ) (hne : X.Nonempty) :
    ∃ Q : E → ↥P.centers, ∀ x ∈ X, dist (Q x).val x < δ / 2 := by
  classical
  have select (x : E) (hx : x ∈ X) : ∃ i : ↥P.centers, dist i.val x < δ / 2 := by
    obtain ⟨a, ha, near⟩ := P.near x hx
    exact ⟨⟨a, ha⟩, (dist_comm a x).trans_lt near⟩
  obtain ⟨v, hv⟩ := P.centers_nonempty_iff.mpr hne
  let Q : E → ↥P.centers := fun x =>
    if hx : x ∈ X then Classical.choose (select x hx) else ⟨v, hv⟩
  refine ⟨Q, fun x hx => ?_⟩
  simpa only [Q, dif_pos hx] using Classical.choose_spec (select x hx)

end W863FiniteNet
