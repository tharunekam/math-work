import W57ExceptionalTranslations
import W57GenericDiameterBoundary
import W57TriangleFreeLexicographic

open Set Metric
open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

/-- At a triangle-free relative lexicographic maximizer, unit and diameter edges
together meet every nontrivial cut. In particular each proper unit component
contains an endpoint of a diameter pair crossing to its complement. -/
theorem relative_active_edge_across_cut {P : ι → ℂ} {D : ℝ} (hM : TriangleFreeLexMaximal P D)
    (S : Finset ι) {u w : ι} (hu : u ∈ S) (hw : w ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, dist (P i) (P j) = 1 ∨ dist (P i) (P j) = D := by
  classical
  by_contra! hnone
  let C := crossCenters P S
  have hnon : C.Nonempty := ⟨P w-P u,mem_crossCenters.mpr ⟨u,hu,w,hw,rfl⟩⟩
  have hcut (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) := (hnone i hi j hj).1
  have hstart (c : ℂ) (hc : c ∈ C) : dist 0 c < D := by
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_crossCenters.mp hc
    have he : dist (0:ℂ) (P j-P i) = dist (P i) (P j) := by
      rw [dist_eq_norm,dist_eq_norm,show (0:ℂ)-(P j-P i) = P i-P j by abel]
    rw [he]
    exact lt_of_le_of_ne (hM.1.1 i j (fun he => hj (he ▸ hi))).2 (hnone i hi j hj).2
  obtain ⟨E,_,hexc⟩ := finite_exceptional_translations hM.1 S hcut
  obtain ⟨t,ht,hupp,c,hc,hdiam⟩ := W57.GenericDiameterBoundary.exists_boundary_outside hnon hstart E
  let Q := cutTranslate P S t
  have hcross (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) :
      1 < dist (Q i) (Q j) ∧ dist (Q i) (Q j) ≤ D := by
    rw [show dist (Q i) (Q j) = dist t (P j-P i) from dist_cutTranslate_cross hi hj t]
    have hz := (mem_crossCenters (P := P) (S := S) (c := P j-P i)).mpr ⟨i,hi,j,hj,rfl⟩
    have hlo := triangleFree_translation_separated hM.1 S hcut t hupp _ hz
    refine ⟨lt_of_le_of_ne hlo (fun eq => ht ((hexc t).mpr ⟨hupp,_,hz,eq.symm⟩)),hupp _ hz⟩
  have same (i j : ι) (h : i ∈ S ↔ j ∈ S) : Q i-Q j = P i-P j := by
    by_cases hi : i ∈ S
    · simp only [Q,cutTranslate,if_pos hi,if_pos (h.mp hi)]; abel
    · simp only [Q,cutTranslate,if_neg hi,if_neg (fun hj => hi (h.mpr hj))]
  have dsame (i j : ι) (h : i ∈ S ↔ j ∈ S) : dist (Q i) (Q j) = dist (P i) (P j) := by
    simpa only [dist_eq_norm] using congrArg norm (same i j h)
  have active_same (i j : ι) (h : dist (P i) (P j) = 1 ∨ dist (P i) (P j) = D) :
      i ∈ S ↔ j ∈ S := by
    constructor
    · intro hi; by_contra hj
      exact h.elim (hnone i hi j hj).1 (hnone i hi j hj).2
    · intro hj; by_contra hi
      rw [dist_comm] at h
      exact h.elim (hnone j hj i hi).1 (hnone j hj i hi).2
  have uncross (i j : ι) (h : ¬ (i ∈ S ↔ j ∈ S)) :
      1 < dist (Q i) (Q j) ∧ dist (Q i) (Q j) ≤ D := by
    by_cases hi : i ∈ S
    · exact hcross i hi j (by tauto)
    · rw [dist_comm]; exact hcross j (by tauto) i hi
  have unit (i j : ι) : dist (Q i) (Q j) = 1 ↔ dist (P i) (P j) = 1 := by
    constructor
    · intro h; by_cases hmem : i ∈ S ↔ j ∈ S
      · rwa [dsame i j hmem] at h
      · exact False.elim ((uncross i j hmem).1.ne' h)
    · intro h; exact (dsame i j (active_same i j (Or.inl h))).trans h
  have hf : Feasible Q D := by
    intro i j hn
    by_cases hmem : i ∈ S ↔ j ∈ S
    · rw [dsame i j hmem]; exact hM.1.1 i j hn
    · exact ⟨(uncross i j hmem).1.le,(uncross i j hmem).2⟩
  have hv : KeepsUnitVectors P Q := fun i j h => same j i (active_same i j (Or.inl h)).symm
  have htq : NoUnitTriangle Q := fun i j k hij hjk hik =>
    hM.1.2.1 i j k ((unit i j).mp hij) ((unit j k).mp hjk) ((unit i k).mp hik)
  have equal_units : pairsAt Q 1 = pairsAt P 1 := by
    ext e; simp [pairsAt,unit]
  have sub : pairsAt P D ⊆ pairsAt Q D := by
    intro e he
    obtain ⟨hne,he⟩ : e.1 ≠ e.2 ∧ dist (P e.1) (P e.2) = D := by simpa [pairsAt] using he
    have hq := (dsame e.1 e.2 (active_same _ _ (Or.inr he))).trans he
    simpa [pairsAt] using And.intro hne hq
  have heq := Finset.eq_of_subset_of_card_le sub (hM.2 Q hf htq hv (congrArg Finset.card equal_units))
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_crossCenters.mp hc
  have hd : dist (Q i) (Q j) = D := (dist_cutTranslate_cross hi hj t).trans hdiam
  have hn : i ≠ j := fun h => hj (h ▸ hi)
  have memQ : (i,j) ∈ pairsAt Q D := by simp [pairsAt,hn,hd]
  rw [← heq] at memQ
  have old : dist (P i) (P j) = D := (Finset.mem_filter.mp memQ).2.2
  exact (hnone i hi j hj).2 old

#print axioms relative_active_edge_across_cut

end W57.ActiveConnectivity
