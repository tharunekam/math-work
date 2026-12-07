import AmalgamationGeometry
import CoverageEmbedding

namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.PatternRestriction

private def extendSite {m n : Nat} (f : Fin m ↪ Fin n) : Fin (m+1) → Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun j => (f j).castSucc)

private theorem extendSite_inj {m n : Nat} (f : Fin m ↪ Fin n) :
    Function.Injective (extendSite f) := by
  intro i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · intro _
    rfl
  · intro h
    have no := congrArg (fun x : Fin (n+1) => x.val) h
    simp only [extendSite,Fin.lastCases_last,Fin.lastCases_castSucc,Fin.val_last,Fin.val_castSucc] at no
    have bound := (f b).isLt
    omega
  · intro h
    have no := congrArg (fun x : Fin (n+1) => x.val) h
    simp only [extendSite,Fin.lastCases_last,Fin.lastCases_castSucc,Fin.val_last,Fin.val_castSucc] at no
    have bound := (f a).isLt
    omega
  · intro h
    simp only [extendSite,Fin.lastCases_castSucc] at h
    exact congrArg Fin.castSucc (f.injective (Fin.castSucc_injective n h))

private theorem label_swap {m k : Nat} (d : Colouring m k) (i j : Fin m) :
    label d i j=label d j i := by unfold label; rw [min_comm i j,max_comm i j]

private theorem star_symmetric {n : Nat} (d : Colouring n 4) (r : Fin n→Fin 4)
    (i j : Fin (n+1)) : addRow d r i j=addRow d r j i := by
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
    simp [addRow,label_swap]

private theorem star_label {n : Nat} (d : Colouring n 4) (r : Fin n→Fin 4)
    (i j : Fin (n+1)) : label (addRow d r) i j=addRow d r i j := by
  by_cases h : i≤j
  · simp only [label,min_eq_left h,max_eq_right h]
  · have rev : j≤i := (lt_of_not_ge h).le
    simpa only [label,min_eq_right rev,max_eq_left rev] using star_symmetric d r j i

def extend_embedding {m n : Nat} {small : Colouring m 4} {big : Colouring n 4}
    (e : Embedding small big) (t : Fin m→Fin 4) (r : Fin n→Fin 4)
    (align : ∀ j, e.colour (t j)=r (e.site j)) :
    Embedding (addRow small t) (addRow big r) where
  site := ⟨extendSite e.site,extendSite_inj e.site⟩
  colour := e.colour
  edges := by
    change ∀ i j, i≠j → label (addRow big r) (extendSite e.site i) (extendSite e.site j)=
      e.colour (label (addRow small t) i j)
    intro i
    refine Fin.lastCases ?_ (fun a => ?_) i <;> intro j <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · intro ne; exact (ne rfl).elim
    · intro _
      simpa only [star_label,extendSite,addRow,Fin.lastCases_last,Fin.lastCases_castSucc] using (align b).symm
    · intro _
      simpa only [star_label,extendSite,addRow,Fin.lastCases_last,Fin.lastCases_castSucc] using (align a).symm
    · intro ne
      simp only [star_label,extendSite,addRow,Fin.lastCases_castSucc]
      exact e.edges a b (fun eq => ne (congrArg Fin.castSucc eq))

theorem pullback {m n : Nat} {small : Colouring m 4} {big : Colouring n 4}
    (e : Embedding small big) (r : Fin n→Fin 4) (actual : Realizable (addRow big r)) :
    ∃ t : Fin m→Fin 4, Realizable (addRow small t) ∧ ∀ j,e.colour (t j)=r (e.site j) := by
  let perm : Equiv.Perm (Fin 4) := Equiv.ofBijective e.colour
    ⟨e.colour.injective,Finite.surjective_of_injective e.colour.injective⟩
  let t : Fin m→Fin 4 := fun j => perm.symm (r (e.site j))
  have align (j : Fin m) : e.colour (t j)=r (e.site j) := perm.apply_symm_apply _
  exact ⟨t,restrict_realization (extend_embedding e t r align) actual,align⟩

def listsParents (b : Block) (allowed : List Nat) : Bool :=
  allowed.all fun z => (List.range b.parents.size).any fun j => b.parents[j]! == z

theorem index_parent (b : Block) (xs : List Nat) (checked : listsParents b xs=true)
    {z : Nat} (mem : z∈xs) : ∃ i : Fin b.parents.size, b.parents[i.val]! = z := by
  have ok := List.all_eq_true.mp checked z mem
  obtain ⟨j,range,eq⟩ := List.any_eq_true.mp ok
  exact ⟨⟨j,List.mem_range.mp range⟩,by simpa using eq⟩

theorem all_spokes (n code : Nat) : AllowedSpokes n code (List.range (4^n)) := by
  intro r _
  exact ⟨encodeRow n r,List.mem_range.mpr (encodeRow_lt n r),digit_encodeRow n r⟩

/-- Restrict at the same exterior point while projecting the old anchor. Only
the deleted site's incident colour remains free after its smaller star is known. -/
theorem inputs_from_anchor {m smallCode : Nat} (b : Block)
    (e : Embedding (packed m smallCode) (packed b.oldSize b.oldCode))
    (size : b.oldSize=m+1) (last : Fin b.oldSize)
    (slots : ∀ j : Fin m, (e.site j).val=b.slots[j.val]!)
    (back : ∀ a : Fin 4, (e.colour a).val=b.back[a.val]!)
    (tail : b.slots[m]! = last.val)
    (previous : List Nat) (declared : listsParents b previous=true)
    (covered : AllowedSpokes m smallCode previous)
    (r : Fin b.oldSize→Fin 4) (actual : Realizable (addRow (packed b.oldSize b.oldCode) r)) :
    Inputs b r := by
  obtain ⟨t,physical,agree⟩ := pullback e r actual
  obtain ⟨z,accept,digits⟩ := covered t physical
  obtain ⟨i,index⟩ := index_parent b previous declared accept
  refine ⟨i,r last,?_⟩
  intro j v loc
  by_cases hj : j.val=m
  · have eq : v=last := Fin.ext (loc.symm.trans (by simpa only [hj] using tail))
    have atEnd : j.val+1=b.oldSize := by omega
    simp only [if_pos atEnd,eq]
  · have jb := j.isLt
    have lower : j.val<m := by omega
    let k : Fin m := ⟨j.val,lower⟩
    have siteEq : e.site k=v := Fin.ext ((slots k).trans loc)
    have old : digit b.parents[i.val]! j.val=t k := by rw [index]; exact digits k
    have value : r v=e.colour (t k) := by rw [←siteEq]; exact (agree k).symm
    have early : j.val+1≠b.oldSize := by omega
    rw [if_neg early,old,value,back]

/-- Once an equal-size representative has been put into the recorded anchor
order, a classification of all its realizable stars also applies in its
original labels. -/
theorem original_order {n : Nat} {canonical raw : Nat}
    (e : Embedding (packed n canonical) (packed n raw))
    (known : ∀ t : Fin n→Fin 4, Realizable (addRow (packed n canonical) t) →
       HasRepresentative Kept (addRow (packed n canonical) t))
    (r : Fin n→Fin 4) (physical : Realizable (addRow (packed n raw) r)) :
    HasRepresentative Kept (addRow (packed n raw) r) := by
  obtain ⟨t,actual,align⟩ := pullback e r physical
  obtain ⟨code,member,⟨f⟩⟩ := known t actual
  exact ⟨code,member,⟨(extend_embedding e t r align).comp f⟩⟩

end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.extend_embedding
#print axioms Erdos132.Amalgamation.pullback
#print axioms Erdos132.Amalgamation.all_spokes
#print axioms Erdos132.Amalgamation.inputs_from_anchor
#print axioms Erdos132.Amalgamation.original_order
