import W57OuterPlane
import W57DegreeCore

/-! Combining the checked hereditary row-count specialization of the FP19
development with a formal proof of the Euclidean consequence of Eppstein’s
2018 edge bound for connected triangle-free penny graphs. -/

open Set Metric EuclideanGeometry EstablishedExternalResults
open scoped Classical

namespace W57.ChordCount

open E99.ContactMinimal E99.Skeleton

/-- Every triangle-free global minimizer has a connected subset of the original
sites containing at least D original unordered diameter chords. -/
theorem exists_connected_core_with_many_diameters {n : ℕ} {A : Finset ℝ²}
    (hA : TriangleFreeMinimizer n A) (hn : 3 ≤ n) :
    ∃ C ⊆ A, diam (C : Set ℝ²) = diam (A : Set ℝ²) ∧
      (Erdos99.contactGraph C).Connected ∧
      diam (A : Set ℝ²) ≤ ((Erdos99.diamPairs C).card : ℝ) := by
  obtain ⟨B,hAB,hB,hrow⟩ := W57.LocalRows.exists_dominated_row_count hA hn
  obtain ⟨p,hp,q,hq,hpq⟩ := hB.1.2.1.2
  have hne : (skeleton B).Nonempty := ⟨p,(mem_skeleton_of_dist_eq_one hp hq hpq).1⟩
  have hconn := skeleton_connected_w57Active hB
  have hdiam := diam_skeleton_w57Active hB
  obtain ⟨C,hCA,hD,hcon,hCS⟩ := W57.DegreeRows.exists_connected_pullback
    hAB (skeleton_subset B) hne hdiam hconn
  refine ⟨C,hCA,hD,hcon,?_⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := exists_dist_eq_diam hne
  have he := W57.OuterDiameter.edge_bound_connected_plane (skeleton_isSeparated hB.1) (skeleton_noUnitTriangle hB.1) hconn hx hy
  have hT := W57.DegreeRows.diamPairs_card_mono hCS
  have hR : 2 * ((skeleton B).card : ℝ) ≤ ((Erdos99.unitEdges (skeleton B)).card : ℝ) +
      ((Erdos99.diamPairs (skeleton B)).card : ℝ) + 2 := by exact_mod_cast hrow
  have htr : ((Erdos99.diamPairs (skeleton B)).card : ℝ) ≤ ((Erdos99.diamPairs C).card : ℝ) :=
    by exact_mod_cast hT
  obtain ⟨_,_,_,hBA,_,_⟩ := hAB
  linarith only [hR, htr, he, hxy, hdiam, hBA]

#print axioms exists_connected_core_with_many_diameters
end W57.ChordCount
