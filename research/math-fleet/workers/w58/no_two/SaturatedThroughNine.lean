import SaturatedCubeEnergy
import EmptyLinkReadback

/-! Every geometric square is covered through dimension nine in a saturated cube
subgraph in which each geometric square has 0, 1, or 3 retained edges.
It suffices to have a three-edge detour at every missing coordinate
edge lying on the boundary of an empty square. -/

open SimpleGraph Finset
open scoped BigOperators Classical

namespace MathFleet.W58.SaturatedThroughNine

open NoTwoDegree
open SaturatedEmptyLink
open EmptyCubeOperators
open EmptyLinkReadback
open SaturatedCubeEnergy

theorem mass_eq_bNat {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) :
    mass H x = (bNat H x : ℝ) := by
  unfold mass emptyOp bNat
  simp only [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j ∧ face H x i j = 0 <;> simp [triangleFlag, h]

theorem signedDegree_eq {n : ℕ} (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n)
    (x : Cube n) : signedDegree H x = 2 * (H.degree x : ℝ) - n := by
  have hs : (∑ i : Fin n, (edge H x i : ℝ)) = (H.degree x : ℝ) := by
    exact_mod_cast edge_sum H hH x
  calc
    _ = 2 * (∑ i : Fin n, (edge H x i : ℝ)) - ∑ _i : Fin n, (1 : ℝ) := by
      simp only [signedDegree, signedOp, sign, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by simp [hs]

/-- The sharp local detour lower bound and signed square identity combine
on the actual Boolean cube. This theorem has no finite search hypotheses. -/
theorem no_empty_of_boundary_saturated {n : ℕ} (hn : n ≤ 9) (H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (hc : FaceCondition H) (hsat : BoundarySaturated H)
    (x : Cube n) {i j : Fin n} (hij : i ≠ j) : face H x i j ≠ 0 := by
  intro hempty
  have mass9 (y : Cube n) (a c : Fin n) (hac : a ≠ c) (hz : face H y a c = 0) :
      9 ≤ bNat H y := by
    rw [bNat_eq_edge_card]
    exact boundary_nine_incident H hc hsat y hac hz
  have bound (y : Cube n) (a c : Fin n) (hac : a ≠ c) (hz : face H y a c = 0) :
      |signedDegree H y| ≤ (n : ℝ) - 4 := by
    have hmass := mass9 y a c hac hz
    have hpos : 0 < bNat H y := by omega
    have hl : (2 : ℝ) ≤ (H.degree y : ℝ) := by
      exact_mod_cast boundary_two_le_degree H hH hc hsat y hpos
    have hu : (H.degree y : ℝ) + 6 ≤ (n : ℝ) := by
      exact_mod_cast boundary_degree_add_six_le H hH hc hsat y hpos
    rw [signedDegree_eq H hH]
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have lower (y : Cube n) (a c : Fin n) (hac : a ≠ c) (hz : face H y a c = 0) :
      (9 : ℝ) ≤ mass H y := by
    rw [mass_eq_bNat]
    exact_mod_cast mass9 y a c hac hz
  have henergy := cube_energy H hc 9 ((n : ℝ)-4) (by norm_num) lower bound x hij hempty
  have hx9 := mass9 x i j hij hempty
  have hxpos : 0 < bNat H x := by omega
  have hd := boundary_two_le_degree H hH hc hsat x hxpos
  have ha := boundary_degree_add_six_le H hH hc hsat x hxpos
  have hcand : n = 8 ∨ n = 9 := by omega
  rcases hcand with h | h <;> norm_num [h] at henergy

theorem no_empty_through_nine {n : ℕ} (hn : n ≤ 9) (H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (hc : FaceCondition H) (hsat : SaturatedDirections H)
    (x : Cube n) {i j : Fin n} (hij : i ≠ j) : face H x i j ≠ 0 :=
  no_empty_of_boundary_saturated hn H hH hc (boundary_of_saturated H hsat) x hij

theorem odd_faces_through_nine {n : ℕ} (hn : n ≤ 9) (H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (hc : FaceCondition H) (hsat : SaturatedDirections H)
    (x : Cube n) {i j : Fin n} (hij : i ≠ j) : face H x i j = 1 ∨ face H x i j = 3 := by
  have hnz := no_empty_through_nine hn H hH hc hsat x hij
  have ha := hc x i j hij
  unfold EmptySquareRungs.Allowed at ha
  omega

/-- Every graph in this class with an empty square admits a missing
boundary edge with no three-edge retained detour. -/
theorem exists_free_boundary {n : ℕ} (hn : n ≤ 9) (H : SimpleGraph (Cube n))
    (hH : H ≤ hypercube n) (hc : FaceCondition H)
    (x : Cube n) {i j : Fin n} (hij : i ≠ j) (he : face H x i j = 0) :
    ∃ (y : Cube n) (a c : Fin n), a ≠ c ∧ face H y a c = 0 ∧
      edge H y a = 0 ∧ ∀ r : Fin n, ¬ Detour H y a r := by
  classical
  by_contra hnone
  have bound : BoundarySaturated H := by
    intro y a c hac hz
    by_contra hmissing
    apply hnone
    exact ⟨y, a, c, hac, hz, (empty_sides H y a c hz).1,
      fun r hr => hmissing ⟨r, hr⟩⟩
  exact no_empty_of_boundary_saturated hn H hH hc bound x hij he

#print axioms no_empty_of_boundary_saturated
#print axioms exists_free_boundary
#print axioms no_empty_through_nine
#print axioms odd_faces_through_nine

end MathFleet.W58.SaturatedThroughNine
