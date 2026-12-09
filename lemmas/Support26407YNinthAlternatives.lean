prelude
import Support26407PredecessorForcing
import Support26407BranchDecode
import Support26407YNinthABCF
import Support26407YNinthABDF
import Support26407YNinthACDF
import Support26407YNinthACDE

namespace Support26407YNinthAlternatives
open Support26407DirectMasks Support26407PredecessorForcing Support26407PackingPhysical

/-- The four displayed Y candidates force a further ordinary prime. -/
theorem fromABCF {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V)
    (ha : 10747903 ∈ V) (hb : 13520383 ∈ V) (hc : 13676287 ∈ V) (hf : 33554167 ∈ V) : 85983067 ∈ V := by
  have known := (add_known (add_known (add_known (add_known base ha) hb) hc) hf)
  exact force h (by decide +kernel) known Support26407YNinthABCF.checked

/-- The four displayed Y candidates force a further ordinary prime. -/
theorem fromABDF {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V)
    (ha : 10747903 ∈ V) (hb : 13520383 ∈ V) (hd : 13770751 ∈ V) (hf : 33554167 ∈ V) : 85983067 ∈ V := by
  have known := (add_known (add_known (add_known (add_known base ha) hb) hd) hf)
  exact force h (by decide +kernel) known Support26407YNinthABDF.checked

/-- The four displayed Y candidates force a further ordinary prime. -/
theorem fromACDF {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V)
    (ha : 10747903 ∈ V) (hc : 13676287 ∈ V) (hd : 13770751 ∈ V) (hf : 33554167 ∈ V) : 69291967 ∈ V := by
  have known := (add_known (add_known (add_known (add_known base ha) hc) hd) hf)
  exact force h (by decide +kernel) known Support26407YNinthACDF.checked

/-- The four displayed Y candidates force a further ordinary prime. -/
theorem fromACDE {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V)
    (ha : 10747903 ∈ V) (hc : 13676287 ∈ V) (hd : 13770751 ∈ V) (he : 16777183 ∈ V) : 177507853 ∈ V := by
  have known := (add_known (add_known (add_known (add_known base ha) hc) hd) he)
  exact force h (by decide +kernel) known Support26407YNinthACDE.checked

/-- Every classified Y mask containing 10747903 forces at least one of the
three listed new primes in the ordinary support. -/
theorem of_actual_mask {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : anchors .y ⊆ V) (classified : actual .y V ∈ Support26407PackingRows.candidates .y)
    (ha : 10747903 ∈ V) : 85983067 ∈ V ∨ 69291967 ∈ V ∨ 177507853 ∈ V := by
  have cls := Support26407BranchConclusion.decode .y V classified
  rw [Support26407BranchConclusion.y_intersections] at cls
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cls
  have pull {s : List Nat} (hs : (names .y).filter (fun p => V.contains p) = s)
      {p : Nat} (hp : p ∈ s) : p ∈ V := by
    rw [← hs] at hp
    exact List.contains_iff_mem.mp (List.mem_filter.mp hp).2
  rcases cls with hACDE | hBCDE | hABCF | hABDF | hACDF
  · exact Or.inr (Or.inr (fromACDE h base ha (pull hACDE (by decide)) (pull hACDE (by decide)) (pull hACDE (by decide))))
  · have present : 10747903 ∈ (names .y).filter (fun p => V.contains p) :=
      List.mem_filter.mpr ⟨by decide, List.contains_iff_mem.mpr ha⟩
    rw [hBCDE] at present
    exact False.elim ((by decide : 10747903 ∉ ([13520383,13676287,13770751,16777183] : List Nat)) present)
  · exact Or.inl (fromABCF h base ha (pull hABCF (by decide)) (pull hABCF (by decide)) (pull hABCF (by decide)))
  · exact Or.inl (fromABDF h base ha (pull hABDF (by decide)) (pull hABDF (by decide)) (pull hABDF (by decide)))
  · exact Or.inr (Or.inl (fromACDF h base ha (pull hACDF (by decide)) (pull hACDF (by decide)) (pull hACDF (by decide))))

#print axioms fromABCF
#print axioms fromABDF
#print axioms fromACDF
#print axioms fromACDE
#print axioms of_actual_mask
end Support26407YNinthAlternatives
