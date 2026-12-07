import RedMask
import FiveRejectionGeometry
import AmalgamationTransport

namespace Erdos132.RedMaskGeometry
open Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Amalgamation

private def appendSite {m n : Nat} (sites : Fin m ↪ Fin n) (v : Fin n) :
    Fin (m+1)→Fin n := Fin.lastCases v sites

private theorem appendSite_inj {m n : Nat} (sites : Fin m ↪ Fin n) (v : Fin n)
    (fresh : ∀i, sites i≠v) : Function.Injective (appendSite sites v) := by
  intro i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · intro _; rfl
  · intro eq
    simp only [appendSite,Fin.lastCases_last,Fin.lastCases_castSucc] at eq
    exact (fresh b eq.symm).elim
  · intro eq
    simp only [appendSite,Fin.lastCases_last,Fin.lastCases_castSucc] at eq
    exact (fresh a eq).elim
  · intro eq
    simp only [appendSite,Fin.lastCases_castSucc] at eq
    exact congrArg Fin.castSucc (sites.injective eq)

private theorem commute {n k : Nat} (d : Colouring n k) (i j : Fin n) :
    label d i j=label d j i := by unfold label; rw [min_comm i j,max_comm i j]

private theorem add_label {n : Nat} (d : Colouring n 4) (r : Fin n→Fin 4)
    (i j : Fin (n+1)) : label (addRow d r) i j=addRow d r i j := by
  by_cases h : i≤j
  · simp only [label,min_eq_left h,max_eq_right h]
  · have rev : j≤i := (lt_of_not_ge h).le
    simp only [label,min_eq_right rev,max_eq_left rev]
    refine Fin.lastCases ?_ (fun a => ?_) j <;>
      refine Fin.lastCases ?_ (fun b => ?_) i <;> simp [addRow,commute]

/-- Add a fixed, fresh exterior site to an embedded four-colour anchor
inside an arbitrary larger palette. Only its incident colours are required. -/
def add_exterior {m n k : Nat} {a : Colouring m 4} {d : Colouring n k}
    (e : Embedding a d) (v : Fin n) (fresh : ∀i, e.site i≠v)
    (t : Fin m→Fin 4) (onSpoke : ∀ i, label d (e.site i) v=e.colour (t i)) :
    Embedding (addRow a t) d where
  site := ⟨appendSite e.site v,appendSite_inj e.site v fresh⟩
  colour := e.colour
  edges := by
    change ∀i j : Fin (m+1), i≠j →
       label d (appendSite e.site v i) (appendSite e.site v j)=e.colour (label (addRow a t) i j)
    intro i
    refine Fin.lastCases ?_ (fun x => ?_) i <;> intro j <;> refine Fin.lastCases ?_ (fun y => ?_) j
    · intro ne; exact (ne rfl).elim
    · intro _
      simp only [appendSite,add_label,addRow,Fin.lastCases_last,Fin.lastCases_castSucc]
      exact (commute d v (e.site y)).trans (onSpoke y)
    · intro _
      simpa only [appendSite,add_label,addRow,Fin.lastCases_last,Fin.lastCases_castSucc] using onSpoke x
    · intro ne
      simp only [appendSite,add_label,addRow,Fin.lastCases_castSucc]
      exact e.edges x y (fun eq => ne (congrArg Fin.castSucc eq))

/-- The complete anchor table controls every exterior star whose surviving
spokes use its four palette images. The other old sites and their incident
colours can be arbitrary. -/
theorem restricted_spoke {m n k code : Nat} {d : Colouring n k}
    (physical : Realizable d) (e : Embedding (packed m code) d)
    (v : Fin n) (fresh : ∀i,e.site i≠v)
    (inPalette : ∀i, ∃ c : Fin 4, label d (e.site i) v=e.colour c)
    (allowed : List Nat) (complete : AllowedSpokes m code allowed) :
    ∃ z∈allowed, ∀i, label d (e.site i) v=e.colour (digit z i.val) := by
  classical
  choose t ht using inPalette
  have anchored := restrict_realization (add_exterior e v fresh t ht) physical
  obtain ⟨z,mem,eq⟩ := complete t anchored
  exact ⟨z,mem,fun i => (ht i).trans (congrArg e.colour (eq i).symm)⟩

/-- After deleting exactly the spokes with the second exceptional colour,
the full list of permitted four-colour rows applies in the original physical
board, including arbitrary vertex and palette relabellings. -/
theorem allowed_after_deleting_red {n : Nat} {d : Colouring n 5} (physical : Realizable d)
    (s : Erdos132.RedMask.Chart) (j : Erdos132.Coverage.Catalogue.Id)
    (cert : Erdos132.RedMask.Good s j)
    (outer : Embedding (Erdos132.FiveColourRejection.board (s.frame.old+1) s.frame.word) d)
    (v : Fin n) (fresh : ∀i,outer.site i≠v)
    (nonred : ∀ a : Fin (s.frame.old+1), Erdos132.RedMask.outside s a.val=false →
      label d (outer.site a) v≠outer.colour 4)
    (allowed : List Nat)
    (complete : AllowedSpokes (Erdos132.Coverage.Catalogue.sites j) (Erdos132.Coverage.Catalogue.codes j) allowed) :
    ∃ z∈allowed, ∀ a : Fin (Erdos132.Coverage.Catalogue.sites j),
      label d (outer.site (Erdos132.FiveColourRejection.token s.frame a.val)) v =
        outer.colour (Erdos132.FiveColourRejection.hue s.frame (digit z a.val)) := by
  obtain ⟨valid,_,_,allHues,mask⟩ := cert
  let inner := Erdos132.FiveColourRejection.physicalEmbedding s.frame j valid
  let e := outer.comp inner
  let perm : Equiv.Perm (Fin 5) := Equiv.ofBijective outer.colour
    ⟨outer.colour.injective,Finite.surjective_of_injective outer.colour.injective⟩
  have usable (i : Fin (Erdos132.Coverage.Catalogue.sites j)) :
      ∃c : Fin 4,label d (e.site i) v=e.colour c := by
    let a := Erdos132.FiveColourRejection.token s.frame i.val
    let k : Fin 5 := perm.symm (label d (outer.site a) v)
    have value : outer.colour k=label d (outer.site a) v := perm.apply_symm_apply _
    have safe : Erdos132.RedMask.outside s a.val=false := (mask a).mpr ⟨i,rfl⟩
    have missing : k≠4 := by
      intro eq
      apply nonred a safe
      simpa only [eq] using value.symm
    obtain ⟨c,same⟩ := allHues k missing
    exact ⟨c,value.symm.trans (congrArg outer.colour same.symm)⟩
  exact restricted_spoke physical e v (fun i => fresh (inner.site i)) usable allowed complete

end Erdos132.RedMaskGeometry
#print axioms Erdos132.RedMaskGeometry.add_exterior
#print axioms Erdos132.RedMaskGeometry.restricted_spoke
#print axioms Erdos132.RedMaskGeometry.allowed_after_deleting_red
