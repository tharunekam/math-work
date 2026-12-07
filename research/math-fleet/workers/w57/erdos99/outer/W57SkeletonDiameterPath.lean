import SkeletonChain.SkeletonEHyp
import W57RelativeOptimizer
import W57UnitComponentLists

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.ActiveConnectivity

/-- Any two labels of the original contact-minimal skeleton are joined by unit steps. -/
theorem reach_of_mem_skeleton {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.IsContactMinimal n A) (i j : A)
    (hi : i.val ∈ E99.Skeleton.skeleton A) (hj : j.val ∈ E99.Skeleton.skeleton A) :
    UnitReach (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) i j := by
  classical
  let f (z : E99.Skeleton.skeleton A) : A := ⟨z.val,E99.Skeleton.skeleton_subset _ z.property⟩
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    ((E99.Skeleton.skeleton_connected hA).preconnected ⟨i.val,hi⟩ ⟨j.val,hj⟩)
  let P (i : A) := Complex.orthonormalBasisOneI.repr.symm i.val
  have hstep (i j : E99.Skeleton.skeleton A)
      (he : (Erdos99.contactGraph (E99.Skeleton.skeleton A)).Adj i j) :
      dist (P (f i)) (P (f j)) = 1 :=
    (Complex.orthonormalBasisOneI.repr.symm.dist_map _ _).trans he
  exact Relation.ReflTransGen.lift f hstep _ _ hr

/-- The pinned connected contact-minimal skeleton supplies an original unit path
joining two labels at the full attained diameter. -/
theorem diameter_path_of_contactMinimal {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.IsContactMinimal n A) :
    ∃ a d : A, UnitReach (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) a d ∧
      dist a.val d.val = diam (A : Set ℝ²) := by
  classical
  obtain ⟨p₀,hp₀,_,_,_⟩ := hA.1.2.1.2
  obtain ⟨p,hp,q,hq,hd⟩ := E99.Skeleton.exists_dist_eq_diam (A := A) ⟨p₀,hp₀⟩
  obtain ⟨hps,hqs⟩ := E99.Skeleton.mem_skeleton_of_dist_eq_diam hA hp hq hd
  exact ⟨⟨p,hp⟩,⟨q,hq⟩,reach_of_mem_skeleton hA _ _ hps hqs,hd⟩

/-- The unit-connectedness statement for labeled representatives transfers back to the
canonical finite plane set. -/
theorem contactGraph_of_label_reach {ι : Type*} [Fintype ι] [Nonempty ι]
    (Q : ι → ℂ) {B : Finset ℝ²}
    (hB : B = Finset.univ.image (fun i => Complex.orthonormalBasisOneI.repr (Q i)))
    (hr : ∀ i j, UnitReach Q i j) : (Erdos99.contactGraph B).Connected := by
  classical
  subst B
  let f (i : ι) := Complex.orthonormalBasisOneI.repr (Q i)
  let g (i : ι) : ↥(Finset.univ.image f) := ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hsurj (p : ↥(Finset.univ.image f)) : ∃ i, g i = p := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp p.property
    exact ⟨i,Subtype.ext hi⟩
  have hstep (i j : ι) (h : dist (Q i) (Q j) = 1) :
      (Erdos99.contactGraph (Finset.univ.image f)).Adj (g i) (g j) :=
    (Complex.orthonormalBasisOneI.repr.dist_map _ _).trans h
  letI : Nonempty ↥(Finset.univ.image f) := ⟨g (Classical.choice (inferInstance : Nonempty ι))⟩
  refine { preconnected := ?_, nonempty := inferInstance }
  intro p q
  obtain ⟨i,rfl⟩ := hsurj p
  obtain ⟨j,rfl⟩ := hsurj q
  exact (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
    (Relation.ReflTransGen.lift g hstep _ _ (hr i j))

/-- The canonical set and the placement on the original labels are both returned.
Every site of the starting contact-minimal skeleton moves by one common translation. -/
theorem completion_of_span_principle
    (hspan : ∀ (A : Finset ℝ²) (Q : A → ℂ) (D : ℝ), TriangleFreeMaximal Q D →
      ∀ a d, UnitReach Q a d → dist (Q a) (Q d) = D → 0 < D → ∀ i j, UnitReach Q i j)
    {n : ℕ} {A : Finset ℝ²} (hA : E99.ContactMinimal.IsContactMinimal n A) :
    ∃ (B : Finset ℝ²) (Q : A → ℂ),
      B = Finset.univ.image (fun i => Complex.orthonormalBasisOneI.repr (Q i)) ∧
      E99.ContactMinimal.TriangleFreeMinimizer n B ∧ diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      TriangleFreeMaximal Q (diam (B : Set ℝ²)) ∧
      KeepsUnitVectors (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) Q ∧
      (∃ v : ℂ, ∀ i : A, i.val ∈ E99.Skeleton.skeleton A →
        Q i = Complex.orthonormalBasisOneI.repr.symm i.val+v) ∧
      (∀ i j, UnitReach Q i j) ∧ (Erdos99.contactGraph B).Connected := by
  classical
  obtain ⟨a,d,hr,hdiam⟩ := diameter_path_of_contactMinimal hA
  obtain ⟨B,Q,himage,hcard,hmin1,hmin,hD,ht,hM,hv⟩ :=
    exists_relative_triangle_free_optimizer hA.1.1 hA.1.2.1 hA.1.2.2.1
      (fun p hp q hq r hr htri => hA.1.2.2.2 ⟨p,hp,q,hq,r,hr,htri⟩)
  obtain ⟨hpath,hvec⟩ := hv.path hr
  have hqd : dist (Q a) (Q d) = diam (B : Set ℝ²) := by
    rw [hD,← hdiam,dist_comm (Q a),dist_eq_norm,hvec,← dist_eq_norm,
      LinearIsometryEquiv.dist_map,dist_comm]
  have hpos : 0 < diam (B : Set ℝ²) := zero_lt_one.trans_le (E99.ContactMinimal.one_le_diam hmin1)
  letI : Nonempty A := ⟨a⟩
  have hreach := hspan A Q _ hM a d hpath hqd hpos
  have hs := (E99.Skeleton.mem_skeleton_of_dist_eq_diam hA a.property d.property hdiam).1
  refine ⟨B,Q,himage,⟨hcard,hmin1,hmin,fun ⟨p,hp,q,hq,r,hr,htri⟩ => ht p hp q hq r hr htri⟩,
    hD,hM,hv,⟨Q a-Complex.orthonormalBasisOneI.repr.symm a.val,?_⟩,hreach,
    contactGraph_of_label_reach Q himage hreach⟩
  intro i hi
  have he := (hv.path (reach_of_mem_skeleton hA a i hs hi)).2
  linear_combination he

#print axioms diameter_path_of_contactMinimal
#print axioms contactGraph_of_label_reach
#print axioms completion_of_span_principle

end W57.ActiveConnectivity
