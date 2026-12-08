import ThreeSpokeLongRows
namespace Erdos132.ThreeSpokeLongExclusion
open Erdos132.PlanarGram Erdos132.ThreeSpokeLongProfiles Erdos132.ThreeSpokeLongScreen
open Erdos132.ThreeSpokeLongPositive Erdos132.ThreeSpokeLongQuadratic

/-- A specified pair of outsiders cannot have unit squared distance.
The three outer frame sides have squared distance three. -/
theorem no_unit_pair (o u v : Plane) (X : Fin 6→Plane)
    (xi : Function.Injective X) (w : Fin 6→Code) (child : Fin 6→Fin 3)
    (sur : Function.Surjective child) {l B t : ℝ} (bp : 0<B) (tp : 1<t)
    (sh : ShapeAt .equilateral o u v) (sp : ∀k,Spokes o u v (X k) l B t (w k))
    (internal : ∀i j,i≠j→child i=child j→sqDist (X i) (X j)=1 ∨ sqDist (X i) (X j)=3)
    (external : ∀i j,child i≠child j→∃k : Fin 3,sqDist (X i) (X j)=l+B*(offset k).atReal t)
    (p q : Fin 6) (ne : p≠q) (unit : sqDist (X p) (X q)=1) : False := by
  classical
  have inj : Function.Injective w := fun i j eq=>xi (code_injective sh (sp i) (eq.symm ▸ sp j))
  have ine : index (w p)≠index (w q) := fun eq=>ne (inj (index_inj eq))
  obtain ⟨i,j,ij,lt,eq⟩ : ∃i j : Fin 6,i≠j ∧ index (w j)<index (w i) ∧ sqDist (X i) (X j)=1 := by
    rcases lt_or_gt_of_ne ine with h|h
    · exact ⟨q,p,ne.symm,h,by simpa only [sqDist,dist_comm (X q) (X p)] using unit⟩
    · exact ⟨p,q,ne,h,unit⟩
  let b : Bank := ⟨.equilateral,w i,w j,1⟩
  have base : Base .equilateral o u v (X i) (X j) l B t (w i) (w j) 1 :=
    ⟨sh,sp i,sp j,by simpa using eq,bp⟩
  have cross (k m : Fin 6) (nk : child k≠child m) :
      RealTest t (outsideList .equilateral (w i) (w j) 1 (w k) (w m)) := by
    obtain ⟨s,hs⟩ := external k m nk
    exact ⟨_,List.mem_map.mpr ⟨s,by simp,rfl⟩,base.outside (sp k) (sp m) hs⟩
  have real : b.Real t := by
    apply six_necessary w inj child sur i j ij _ _ _ (fun k=>base.hit (sp k)) _ cross
    intro k m nn
    by_cases h : child k=child m
    · rcases internal k m nn h with one|three
      · exact ⟨insideTest .equilateral (w i) (w j) 1 (w k) (w m) 1,
          List.mem_append_left _ (by simp [insideList]),base.inside (sp k) (sp m) (by simpa using one : sqDist (X k) (X m)=((1:ℤ):ℝ))⟩
      · exact ⟨insideTest .equilateral (w i) (w j) 1 (w k) (w m) 3,
          List.mem_append_left _ (by simp [insideList]),base.inside (sp k) (sp m) (by simpa using three : sqDist (X k) (X m)=((3:ℤ):ℝ))⟩
    · obtain ⟨poly,mem,zero⟩ := cross k m h
      exact ⟨poly,List.mem_append_right _ mem,zero⟩
  have row := List.all_eq_true.mp (certified (index_lt (w i))) (index (w j)) (List.mem_range.mpr lt)
  obtain ⟨caseT,signed⟩ := Bool.and_eq_true.mp row
  have test : (blank b.den || bankPass b)=true := by
    simpa only [casePass,decode_index,b] using caseT
  obtain ⟨z,hz,zt⟩ := selected_of_allowed (show allowed t from by
    rcases Bool.or_eq_true.mp test with blankD|pass
    · have zero := blank_zero (t:=t) b.den blankD
      change (sep .equilateral (w i) (w j)).atReal t=0 at zero
      have scale := base.scale
      rw [zero,mul_zero] at scale
      norm_num [Shape.D,Shape.g,Shape.r,Shape.s,Shape.third] at scale
    · exact bankPass_sound b tp real pass)
  subst t
  have reject := List.all_eq_true.mp signed z hz
  have impossible : (geZero (neg (Eij b z)) || !(signedScreen b z))=true := by
    simpa only [forbidAt,decode_index,b] using reject
  have hit : signedScreen b z=true :=
    actual_signed b o u v X w inj child sur i j ij rfl rfl z (by decide) base sp internal external
  have good : geZero (neg (Eij b z))=false := by
    apply Bool.eq_false_iff.mpr
    intro test
    have h := (geZero_iff _).mp test
    rw [embed_neg,neg_nonneg] at h
    exact (not_le_of_gt (denominator_pos (by decide : 0<b.a) base)) h
  simp [good,hit] at impossible

#print axioms no_unit_pair
end Erdos132.ThreeSpokeLongExclusion
