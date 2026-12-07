import W57ConnectedOptimizer
import W57DegreeCore

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.ActiveConnectivity

/-- Hereditary minimization and the checked pullback of its connected skeleton supply
a diameter-spanning path inside the particular original placement. -/
theorem diameter_path_of_triangleFreeMinimizer {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) :
    ∃ a d : A, UnitReach (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) a d ∧
      dist a.val d.val = diam (A : Set ℝ²) := by
  classical
  obtain ⟨B,hAB,hB⟩ := W57.Active.exists_minimal hA
  obtain ⟨p,hp,q,hq,hpq⟩ := hB.1.2.1.2
  have hne : (E99.Skeleton.skeleton B).Nonempty :=
    ⟨p,(E99.Skeleton.mem_skeleton_of_dist_eq_one hp hq hpq).1⟩
  obtain ⟨C,hCA,hD,hconn,_⟩ := W57.DegreeRows.exists_connected_pullback hAB
    (E99.Skeleton.skeleton_subset B) hne (E99.Skeleton.diam_skeleton_w57Active hB)
    (E99.Skeleton.skeleton_connected_w57Active hB)
  obtain ⟨c⟩ := hconn.nonempty
  obtain ⟨p,hp,q,hq,hd⟩ := E99.Skeleton.exists_dist_eq_diam (A:=C) ⟨c.val,c.property⟩
  let f (i : C) : A := ⟨i.val,hCA i.property⟩
  let P (i : A) := Complex.orthonormalBasisOneI.repr.symm i.val
  let a : C := ⟨p,hp⟩
  let d : C := ⟨q,hq⟩
  have hstep (i j : C) (h : (Erdos99.contactGraph C).Adj i j) :
      dist (P (f i)) (P (f j))=1 := (Complex.orthonormalBasisOneI.repr.symm.dist_map _ _).trans h
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hconn.preconnected a d)
  exact ⟨f a,f d,Relation.ReflTransGen.lift f hstep a d hr,hd.trans hD⟩

/-- Every original triangle-free global optimizer, at any admissible size, has a
connected triangle-free completion with the same cardinal and diameter. All of its
old unit vectors survive. Every original unit component moves by one translation. -/
theorem connected_completion_of_triangleFreeMinimizer {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) :
    ∃ (B : Finset ℝ²) (Q : A → ℂ),
      B = Finset.univ.image (fun i => Complex.orthonormalBasisOneI.repr (Q i)) ∧
      E99.ContactMinimal.TriangleFreeMinimizer n B ∧ diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      TriangleFreeMaximal Q (diam (B : Set ℝ²)) ∧
      KeepsUnitVectors (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) Q ∧
      (∀ i : A, ∃ v : ℂ, ∀ j : A,
        UnitReach (fun k : A => Complex.orthonormalBasisOneI.repr.symm k.val) i j →
        Q j = Complex.orthonormalBasisOneI.repr.symm j.val+v) ∧
      (∀ i j, UnitReach Q i j) ∧ (Erdos99.contactGraph B).Connected := by
  classical
  obtain ⟨a,d,hr,hdiam⟩ := diameter_path_of_triangleFreeMinimizer hA
  obtain ⟨B,Q,himage,hcard,hmin1,hmin,hD,ht,hM,hv⟩ :=
    exists_relative_triangle_free_optimizer hA.1 hA.2.1 hA.2.2.1
      (fun p hp q hq r hr htri => hA.2.2.2 ⟨p,hp,q,hq,r,hr,htri⟩)
  obtain ⟨hpath,hvec⟩ := hv.path hr
  have hqd : dist (Q a) (Q d) = diam (B : Set ℝ²) := by
    rw [hD,← hdiam,dist_comm (Q a),dist_eq_norm,hvec,← dist_eq_norm,
      LinearIsometryEquiv.dist_map,dist_comm]
  have hpos : 0 < diam (B : Set ℝ²) := zero_lt_one.trans_le (E99.ContactMinimal.one_le_diam hmin1)
  letI : Nonempty A := ⟨a⟩
  have hreach := connected_of_diameter_unit_path hM hpath hqd hpos
  refine ⟨B,Q,himage,⟨hcard,hmin1,hmin,fun ⟨p,hp,q,hq,r,hr,htri⟩ => ht p hp q hq r hr htri⟩,
    hD,hM,hv,?_,hreach,contactGraph_of_label_reach Q himage hreach⟩
  intro i
  refine ⟨Q i-Complex.orthonormalBasisOneI.repr.symm i.val,?_⟩
  intro j hj
  have hdiff := (hv.path hj).2
  linear_combination hdiff

#print axioms diameter_path_of_triangleFreeMinimizer
#print axioms connected_completion_of_triangleFreeMinimizer

end W57.ActiveConnectivity
