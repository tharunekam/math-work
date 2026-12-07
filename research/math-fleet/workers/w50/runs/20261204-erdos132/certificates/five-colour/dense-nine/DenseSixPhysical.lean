import DenseAllSix
import DenseSixRetained

namespace Erdos132.DenseSixPhysical
open Erdos132.DenseProjection Erdos132.PatternRestriction Erdos132.Coverage
open Erdos132.Coverage.Catalogue

private def idOf (j : Fin 111) : Id := ⟨5359+j.val,by omega⟩

private theorem exact_codes : ∀ j : Fin 111, AllSix.roots[j.val]! = codes (idOf j) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem catalogue (d : Colouring 6 4) (realized : Realizable d) :
    ∃ j : Fin 111, Nonempty (Embedding (packed 6 AllSix.roots[j.val]!) d) := by
  obtain ⟨i,lower,hi,⟨e⟩⟩ := DenseSixRetained.physical d realized
  let j : Fin 111 := ⟨i.val-5359,by omega⟩
  have same : idOf j=i := Fin.ext (by dsimp [idOf,j]; omega)
  refine ⟨j,?_⟩
  rw [exact_codes j,same]
  exact ⟨e⟩

def digits {k : Nat} (d : Colouring 6 k) : List (Fin k) :=
  [label d 0 1,label d 0 2,label d 0 3,label d 0 4,label d 0 5,label d 1 2,label d 1 3,label d 1 4,label d 1 5,label d 2 3,label d 2 4,label d 2 5,label d 3 4,label d 3 5,label d 4 5]

private def reordered (code : Nat) (v : Equiv.Perm (Fin 6)) : List (Fin 4) :=
  [label (packed 6 code) (v 0) (v 1),label (packed 6 code) (v 0) (v 2),label (packed 6 code) (v 0) (v 3),label (packed 6 code) (v 0) (v 4),label (packed 6 code) (v 0) (v 5),label (packed 6 code) (v 1) (v 2),label (packed 6 code) (v 1) (v 3),label (packed 6 code) (v 1) (v 4),label (packed 6 code) (v 1) (v 5),label (packed 6 code) (v 2) (v 3),label (packed 6 code) (v 2) (v 4),label (packed 6 code) (v 2) (v 5),label (packed 6 code) (v 3) (v 4),label (packed 6 code) (v 3) (v 5),label (packed 6 code) (v 4) (v 5)]

private def chart (v : Equiv.Perm (Fin 6)) : List Nat :=
  [(v 0).val,(v 1).val,(v 2).val,(v 3).val,(v 4).val,(v 5).val]

private theorem root_digit (code : Nat) (a b : Fin 6) :
    (label (packed 6 code) a b).val = edgeColour code a.val b.val := by
  by_cases h : a≤b
  · have ab : a.val≤b.val := h
    simp [label,packed,edgePos,edgeColour,min_eq_left h,max_eq_right h,min_eq_left ab,max_eq_right ab]
  · have ba : b≤a := (lt_of_not_ge h).le
    have bv : b.val≤a.val := ba
    simp [label,packed,edgePos,edgeColour,min_eq_right ba,max_eq_left ba,min_eq_right bv,max_eq_left bv]

private theorem table (code : Nat) (v : Equiv.Perm (Fin 6)) :
    chartWord code (chart v) = (reordered code v).map Fin.val := by
  unfold chartWord chart reordered edges6
  simp only [List.map_cons,List.map_nil,root_digit] <;> rfl

abbrev AllRootsChecked := ∀ j : Fin 111, AllSix.checkRoot (AllSix.roots[j.val]!) = true

private theorem allowed_chart (audited : AllRootsChecked) (j : Fin 111) (v : Equiv.Perm (Fin 6)) :
    AllSix.recognizes (encoded (chartWord AllSix.roots[j.val]! (chart v)))=true := by
  apply AllSix.recognizes_every_labelling _ (audited j) _ rfl
  · simp [chart,Fin.val_inj]
  · intro a ha
    simp only [chart,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact List.mem_range.mpr (Fin.isLt _)

/-- Every physical, labelled upper-triangular six-site four-colour word is
accepted by the same finite predicate used in the nine-site row checks. -/
theorem recognizes_of_roots (audited : AllRootsChecked) (d : Colouring 6 4) (realized : Realizable d) :
    AllSix.recognizes (encoded (digits d))=true := by
  classical
  obtain ⟨j,⟨e⟩⟩ := catalogue d realized
  let code := AllSix.roots[j.val]!
  let u : Equiv.Perm (Fin 6) := Equiv.ofBijective e.site (Finite.injective_iff_bijective.mp e.site.injective)
  let v := u.symm
  have inv (i : Fin 6) : e.site (v i)=i := u.apply_symm_apply i
  have edge (a b : Fin 6) (ne : a≠b) :
      label d a b=e.colour (label (packed 6 code) (v a) (v b)) := by
    simpa only [inv] using e.edges (v a) (v b) (v.injective.ne ne)
  have eq : digits d=(reordered code v).map e.colour := by
    unfold digits reordered
    simp only [List.map_cons,List.map_nil]
    rw [edge 0 1 (by decide),edge 0 2 (by decide),edge 0 3 (by decide),edge 0 4 (by decide),edge 0 5 (by decide),edge 1 2 (by decide),edge 1 3 (by decide),edge 1 4 (by decide),edge 1 5 (by decide),edge 2 3 (by decide),edge 2 4 (by decide),edge 2 5 (by decide),edge 3 4 (by decide),edge 3 5 (by decide),edge 4 5 (by decide)]
  have same : encoded (digits d) = encoded (chartWord code (chart v)) := by
    rw [eq,encoded_map _ (fun h => e.colour.injective h),table,
      encoded_map _ (fun h => Fin.ext h)]
  rw [same]
  exact allowed_chart audited j v

end Erdos132.DenseSixPhysical
#print axioms Erdos132.DenseSixPhysical.catalogue
#print axioms Erdos132.DenseSixPhysical.recognizes_of_roots
