import VegaDonors

/-!
# Removing a reflection orientation from the second literal-core donor

Session `sess-20261214-0605-46fb`. The original graph, weights, independent-set
bound and donor interface are those of W9061604, W160, W17 and the contributors
credited in `VegaDonors` and its unchanged input modules.

The permutation below uses the original second donor's `Fin 14` indexing.
Index 13 denotes original Vega16 label 14. It preserves the eight-vertex core
and the donor graph. A proof restricted by `w 5 ≤ w 0` therefore suffices for
the full, asymmetric donor domain. This module proves that reduction only;
it does not supply the oriented sparse-half theorem as a hypothesis-free fact.
-/

namespace E128Session46fb.Reflection

open W9061604VegaDonors
open scoped BigOperators

/-- Reflection in the original second donor's fourteen-coordinate indexing. -/
def rho (i : X) : X :=
  ![5, 4, 3, 2, 1, 0, 7, 6, 12, 11, 10, 9, 8, 13] i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rho_involutive : ∀ i : X, rho (rho i) = i := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rho_edges : ∀ i j : X,
    donorRel true (rho i) (rho j) ↔ donorRel true i j := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rho_selected : ∀ i : X,
    selected (2 : Fin 4) (rho i) = selected (2 : Fin 4) i := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rho_occupied : ∀ i : X,
    occupied (2 : Fin 4) (rho i) = occupied (2 : Fin 4) i := by decide +kernel

theorem rho_zero : rho (0 : X) = 5 := rfl

theorem rho_five : rho (5 : X) = 0 := rfl

/-- Reindex a real sum using the involution. -/
theorem sum_rho (f : X → ℝ) : (∑ i, f (rho i)) = ∑ i, f i := by
  classical
  apply Finset.sum_bij (fun i _ => rho i)
  · intro i _
    exact Finset.mem_univ (rho i)
  · intro i _ j _ hij
    have h := congrArg rho hij
    simpa only [rho_involutive] using h
  · intro j _
    exact ⟨rho j, Finset.mem_univ _, rho_involutive j⟩
  · intro i _
    rfl

/-- The strict heavy-core condition is unchanged by reflection. -/
theorem heavy_rho (w : X → ℝ) :
    Heavy (2 : Fin 4) (fun i => w (rho i)) ↔ Heavy (2 : Fin 4) w := by
  have hs : (∑ i, if selected (2 : Fin 4) i then w (rho i) else 0) =
      ∑ i, if selected (2 : Fin 4) i then w i else 0 := by
    calc
      _ = ∑ i, if selected (2 : Fin 4) (rho i) then w (rho i) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [rho_selected i]
      _ = _ := sum_rho (fun i => if selected (2 : Fin 4) i then w i else 0)
  change (1 / 2 < _) ↔ (1 / 2 < _)
  rw [hs]

/-- Reflection preserves both the original heavy condition and image support. -/
theorem imageRegion_rho (w : X → ℝ) (h : ImageRegion (2 : Fin 4) w) :
    ImageRegion (2 : Fin 4) (fun i => w (rho i)) := by
  refine ⟨(heavy_rho w).mpr h.1, ?_⟩
  intro i hi
  apply h.2 (rho i)
  rw [rho_occupied i]
  exact hi

/-- Every independent-set mass bound transports without any symmetry premise
on the weights. -/
theorem independent_bound_rho (w : X → ℝ)
    (hind : ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
      (∑ i, if a i then w i else 0) ≤ 2 / 5) :
    ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
      (∑ i, if a i then w (rho i) else 0) ≤ 2 / 5 := by
  intro a ha
  have hb : ∀ i j, a (rho i) = true → a (rho j) = true →
      ¬ donorRel true i j := by
    intro i j hi hj hij
    exact ha (rho i) (rho j) hi hj ((rho_edges i j).mpr hij)
  calc
    (∑ i, if a i then w (rho i) else 0) =
        ∑ i, if a (rho i) then w i else 0 := by
      simpa only [rho_involutive] using
        sum_rho (fun i => if a (rho i) then w i else 0)
    _ ≤ 2 / 5 := hind (fun i => a (rho i)) hb

/-- Ordered edge energy, including both edge directions, is unchanged. -/
theorem edge_rho (t : X → ℝ) :
    W160Interpolation.edge (donorRel true) (fun i => t (rho i))
      (fun i => t (rho i)) = W160Interpolation.edge (donorRel true) t t := by
  unfold W160Interpolation.edge
  calc
    (∑ i, ∑ j, if donorRel true i j then t (rho i) * t (rho j) else 0) =
        ∑ i, ∑ j,
          if donorRel true (rho i) (rho j) then t (rho i) * t (rho j) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [rho_edges i j]
    _ = ∑ i, ∑ j, if donorRel true (rho i) j then t (rho i) * t j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_rho (fun j => if donorRel true (rho i) j then t (rho i) * t j else 0)
    _ = ∑ i, ∑ j, if donorRel true i j then t i * t j else 0 :=
      sum_rho (fun i => ∑ j, if donorRel true i j then t i * t j else 0)

/-- A single certified orientation covers every original asymmetric weighting.
The oriented theorem remains the only premise of this reduction. -/
theorem sparse_of_oriented :
    SparseOn true (fun w => ImageRegion (2 : Fin 4) w ∧ w 5 ≤ w 0) →
      SparseOn true (ImageRegion (2 : Fin 4)) := by
  intro oriented w hw hn hind hregion
  by_cases horder : w 5 ≤ w 0
  · exact oriented w hw hn hind ⟨hregion, horder⟩
  · let wr : X → ℝ := fun i => w (rho i)
    have hwr : ∀ i, 0 ≤ wr i := fun i => hw (rho i)
    have hnr : (∑ i, wr i) = 1 := (sum_rho w).trans hn
    have hregionr : ImageRegion (2 : Fin 4) wr := imageRegion_rho w hregion
    have hindr : ∀ a : X → Bool,
        (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
        (∑ i, if a i then wr i else 0) ≤ 2 / 5 := independent_bound_rho w hind
    have horderr : wr 5 ≤ wr 0 := by
      change w (rho 5) ≤ w (rho 0)
      rw [rho_five, rho_zero]
      exact le_of_lt (lt_of_not_ge horder)
    obtain ⟨t, ht, hm, he⟩ := oriented wr hwr hnr hindr ⟨hregionr, horderr⟩
    refine ⟨fun i => t (rho i), ?_, (sum_rho t).trans hm, ?_⟩
    · intro i
      simpa only [wr, rho_involutive] using ht (rho i)
    · exact (edge_rho t).le.trans he

end E128Session46fb.Reflection
