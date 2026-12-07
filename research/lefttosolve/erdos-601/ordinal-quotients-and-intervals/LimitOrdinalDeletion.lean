import Mathlib.SetTheory.Ordinal.Basic

namespace OrdinalRay

open Ordinal Set

/-- Deleting a point preserves the type of a well-ordered subset with
no last element. Shift each point from the deletion onward to its immediate
successor in the subset's own order. -/
theorem typeLT_delete_one_of_prelimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (lim : Order.IsSuccPrelimit (typeLT S)) (v : V) :
    typeLT (S \ {v} : Set V) = typeLT S := by
  classical
  let : NoMaxOrder S := Ordinal.isSuccPrelimit_type_lt_iff.mp lim
  have existsNext (a : S) : ∃ b : S, a < b ∧ ∀ c : S, a < c → b ≤ c := by
    obtain ⟨b,hb,least⟩ := wellFounded_lt.has_min (Set.Ioi a) (exists_gt a)
    exact ⟨b,hb,fun c hc => le_of_not_gt (least c hc)⟩
  choose next greater smallest using existsNext
  let f (x : S) : S := if x.val < v then x else next x
  have avoids (x : S) : (f x).val ≠ v := by
    by_cases before : x.val < v
    · simpa only [f,before,↓reduceIte] using before.ne
    · have le : v ≤ x.val := le_of_not_gt before
      simpa only [f,before,↓reduceIte] using (show v < (next x).val from le.trans_lt (greater x)).ne'
  have mono : StrictMono f := by
    intro x y xy
    by_cases before : y.val < v
    · have bx : x.val < v := (show x.val < y.val from xy).trans before
      simpa only [f,before,bx,↓reduceIte] using xy
    · by_cases bx : x.val < v
      · simpa only [f,before,bx,↓reduceIte] using xy.trans (greater y)
      · simpa only [f,before,bx,↓reduceIte] using (smallest x y xy).trans_lt (greater y)
  let g (x : S) : (S \ {v} : Set V) := ⟨(f x).val,(f x).property,avoids x⟩
  have lower : typeLT S ≤ typeLT (S \ {v} : Set V) := Ordinal.type_le_iff'.mpr
    ⟨RelEmbedding.ofMonotone g (fun _ _ h => mono h)⟩
  have upper : typeLT (S \ {v} : Set V) ≤ typeLT S := Ordinal.type_le_iff'.mpr
    ⟨RelEmbedding.ofMonotone (fun x : (S \ {v} : Set V) => (⟨x.val,x.property.1⟩ : S)) (fun _ _ h => h)⟩
  exact upper.antisymm lower

/-- Every finite deletion preserves any zero or limit order type, including
decomposable uncountable ordinals. -/
theorem typeLT_delete_finite_of_prelimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (lim : Order.IsSuccPrelimit (typeLT S)) (F : Finset V) :
    typeLT (S \ (F : Set V) : Set V) = typeLT S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have eq : S \ (↑(∅ : Finset V) : Set V) = S := by
      ext a
      exact ⟨fun h => h.1,fun h => ⟨h,Finset.notMem_empty a⟩⟩
    rw [eq]
  | @insert v F _ ih =>
    have eq : (S \ (↑(insert v F) : Set V)) = (S \ (F : Set V)) \ {v} := by
      ext x
      simp only [Set.mem_sdiff,Finset.mem_coe,Finset.mem_insert,Set.mem_singleton_iff]
      tauto
    rw [eq,typeLT_delete_one_of_prelimit _ (ih ▸ lim) v,ih]

end OrdinalRay

#print axioms OrdinalRay.typeLT_delete_one_of_prelimit
#print axioms OrdinalRay.typeLT_delete_finite_of_prelimit
