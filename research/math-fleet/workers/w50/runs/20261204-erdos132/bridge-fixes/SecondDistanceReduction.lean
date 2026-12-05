import SecondDistanceCore
import OMAReductions.R_erdos_132_R2_H1_R1

namespace Erdos132.SecondDistanceCore
open OMA.S_erdos_132 (pairMultiplicity)
open OMA.R_erdos_132_R2 (offDiag_dist_card_le_of_upper_rank)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def larger (S : Finset Plane) (d : ℝ) : Finset ℝ :=
  (S.offDiag.image (fun p => dist p.1 p.2)).filter (d < ·)

theorem larger_mono {T S : Finset Plane} (h : T ⊆ S) (d : ℝ) :
    larger T d ⊆ larger S d := by
  intro r hr
  obtain ⟨him, gt⟩ := Finset.mem_filter.mp hr
  obtain ⟨⟨x,y⟩, hp, rfl⟩ := Finset.mem_image.mp him
  obtain ⟨hx, hy, ne⟩ := Finset.mem_offDiag.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_offDiag.mpr ⟨h hx, h hy, ne⟩, rfl⟩, gt⟩

theorem arcs_le_of_degree_le_three (S : Finset Plane) (d : ℝ)
    (deg : ∀ v ∈ S, (neighbors (fun x y => dist x y = d) S v).card ≤ 3) :
    (arcs (fun x y => dist x y = d) S).card ≤ 3 * S.card := by
  classical
  let E := arcs (fun x y => dist x y = d) S
  have eqn : E.filter (fun p => p.1 ∈ S) = E := by
    ext ⟨x,y⟩
    simp [E, arcs, Finset.mem_offDiag, and_assoc, and_left_comm, and_comm]
  have fiber (v : Plane) : (E.filter (fun p => p.1 = v)).card ≤
      (neighbors (fun x y => dist x y = d) S v).card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨x,y⟩ hp
      obtain ⟨hE, hxv⟩ := Finset.mem_filter.mp hp
      change x = v at hxv
      subst x
      obtain ⟨hxy, hd⟩ := Finset.mem_filter.mp hE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_offDiag.mp hxy).2.1, hd⟩
    · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
      have h₁ : x = v := (Finset.mem_filter.mp hx).2
      have h₂ : z = v := (Finset.mem_filter.mp hz).2
      exact Prod.ext (h₁.trans h₂.symm) he
  calc E.card = (E.filter (fun p => p.1 ∈ S)).card := by rw [eqn]
    _ = ∑ v ∈ S, (E.filter (fun p => p.1 = v)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter (s := E) (t := S) (g := Prod.fst)).symm
    _ ≤ ∑ _v ∈ S, 3 := Finset.sum_le_sum fun v hv => (fiber v).trans (deg v hv)
    _ = 3 * S.card := by simp [Nat.mul_comm]

/-- The geometric input only has to treat true second distances in induced graphs
with minimum degree two, independent degree-two vertices and a vertex of degree four or more. -/
theorem second_distance_of_core
    (geometric : ∀ (T : Finset Plane) (d : ℝ), 0 < d → (larger T d).card = 1 →
      (∀ v ∈ T, 2 ≤ (neighbors (fun x y => dist x y = d) T v).card) →
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → dist u v = d →
        (neighbors (fun x y => dist x y = d) T u).card = 2 →
        (neighbors (fun x y => dist x y = d) T v).card ≠ 2) →
      (∃ v ∈ T, 4 ≤ (neighbors (fun x y => dist x y = d) T v).card) →
      (arcs (fun x y => dist x y = d) T).card ≤ 3 * T.card) :
    OMA.R_erdos_132_R2_H1_R1.H1 := by
  classical
  intro S d hd hrank
  let R := fun (x y : Plane) => dist x y = d
  have symm : ∀ x y, R x y → R y x := fun x y h => (dist_comm y x).trans h
  have total := bound_of_core R symm S (by
    intro T sub low independent
    have upper : (larger T d).card ≤ 1 := (Finset.card_le_card (larger_mono sub d)).trans hrank
    by_cases hzero : (larger T d).card = 0
    · have h := offDiag_dist_card_le_of_upper_rank T.card T d 0 rfl hd (by exact hzero.le)
      change (T.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 3 * T.card
      refine le_trans ?_ (h.trans (Nat.mul_le_mul_right T.card (by decide : 2*(4*0+1) ≤ 3)))
      apply Finset.card_le_card
      intro p hp
      exact Finset.mem_filter.mpr (Finset.mem_filter.mp hp)
    by_cases high : ∃ v ∈ T, 4 ≤ (neighbors R T v).card
    · exact geometric T d hd (by omega) low independent high
    push Not at high
    exact arcs_le_of_degree_le_three T d fun v hv => Nat.le_of_lt_succ (high v hv))
  change 2 * ((S.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2) ≤ 3 * S.card
  change (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 3 * S.card at total
  omega

#print axioms Erdos132.SecondDistanceCore.second_distance_of_core
end Erdos132.SecondDistanceCore
