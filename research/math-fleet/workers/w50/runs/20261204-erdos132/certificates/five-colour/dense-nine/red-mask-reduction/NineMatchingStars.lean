import NineStarHistogram

namespace Erdos132.NineMatchingStars
open Erdos132.PatternRestriction Erdos132.FiveColourRejection Erdos132.NineExteriorGeometry
open Erdos132.NineStarLink Erdos132.RedMask Erdos132.NineHistogram

def thirdSlot (m root w z t : Nat) (a b c : Fin 5) (i j : Nat) : Fin 5 :=
  if j<m+2 then labelAt (two m root w z a) i j
  else if i<m then digit5 t i else if i=m then b else c

def three (m root w z t : Nat) (a b c : Fin 5) : Colouring (m+3) 5 :=
  fun i j => thirdSlot m root w z t a b c i.val j.val

section
variable {m n root : Nat} {d : Colouring n 5} (e : Embedding (board m root) d)
variable (x y : Fin n) (hx : ∀i,e.site i≠x) (hy : ∀i,e.site i≠y) (xy : x≠y)

theorem two_old (i : Fin m) : (twoEmbedding e x y hx hy xy).site i.castSucc.castSucc=e.site i := by
  change append _ y _ i.castSucc.castSucc=e.site i
  rw [append_old]
  exact append_old e.site x hx i

theorem two_first : (twoEmbedding e x y hx hy xy).site (Fin.last m).castSucc=x := by
  change append _ y _ (Fin.last m).castSucc=x
  rw [append_old]
  exact append_last e.site x hx

theorem two_second : (twoEmbedding e x y hx hy xy).site (Fin.last (m+1))=y := by
  change append _ y _ (Fin.last (m+1))=y
  exact append_last _ _ _

end

/-- Order the three exterior sites after the six anchor sites and preserve
every one of their spokes and the three exterior-to-exterior distances. -/
noncomputable def threeEmbedding {m n root : Nat} {d : Colouring n 5} (e : Embedding (board m root) d)
    (x y z : Fin n) (hx : ∀i,e.site i≠x) (hy : ∀i,e.site i≠y) (hz : ∀i,e.site i≠z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    Embedding (three m root (radial e x) (radial e y) (radial e z) (inverseHue e (label d x y))
      (inverseHue e (label d x z)) (inverseHue e (label d y z))) d := by
  let first := twoEmbedding e x y hx hy xy
  let b := inverseHue e (label d x z)
  let c := inverseHue e (label d y z)
  let row : Fin (m+2)→Fin 5 := Fin.lastCases c (Fin.lastCases b (fun i : Fin m => digit5 (radial e z) i.val))
  have outside : ∀i,first.site i≠z := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (two_second e x y hx hy xy).symm ▸ yz
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · exact (two_first e x y hx hy xy).symm ▸ xz
      · exact (two_old e x y hx hy xy k).symm ▸ hz k
  refine appendRow _ first z outside row ?_ ?_ ?_
  · intro i j _
    simp only [three,thirdSlot,Fin.val_castSucc,if_pos j.isLt,table]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [three,thirdSlot,row,c]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [three,thirdSlot,row,b]
      · simp [three,thirdSlot,row,k.isLt]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change label d (first.site (Fin.last (m+1))) z=e.colour (row (Fin.last (m+1)))
      rw [two_second e x y hx hy xy]
      exact ((inverseHue e).symm_apply_apply _).symm
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · change label d (first.site (Fin.last m).castSucc) z=e.colour (row (Fin.last m).castSucc)
        rw [two_first e x y hx hy xy]
        exact ((inverseHue e).symm_apply_apply _).symm
      · change label d (first.site k.castSucc.castSucc) z=e.colour (row k.castSucc.castSucc)
        rw [two_old e x y hx hy xy k]
        simpa only [row,Fin.lastCases_castSucc] using (radial_edge e z k).symm

theorem counted (m root w z t : Nat) (a b c v : Fin 5) :
    pairCount (three m root w z t a b c) v=
      (triangle m (oldSlot m root)).count v.val+
      (digits m w).count v.val+(digits m z).count v.val+(digits m t).count v.val+
      indicator v.val a.val+indicator v.val b.val+indicator v.val c.val := by
  let front := fun i j => (labelAt (two m root w z a) i j).val
  let full := fun i j => (thirdSlot m root w z t a b c i j).val
  let row (i : Nat) := if i<m then (digit5 t i).val else if i=m then b.val else c.val
  have prefix (i j : Nat) (_ : i<j) (bound : j<m+2) : full i j=front i j := by
    simp [full,front,thirdSlot,bound]
  have last (i : Nat) (_ : i<m+2) : full i (m+2)=row i := by
    by_cases inside : i<m <;> by_cases eq : i=m <;> simp [full,thirdSlot,row,inside,eq]
  have prev := counted_triangle (table (two m root w z a)) v front (fun _ _ _ => rfl)
  have all := counted_triangle (three m root w z t a b c) v full (fun _ _ _ => rfl)
  change pairCount _ _=(triangle (m+2) front).count _ at prev
  have tail : ((List.range (m+2)).map row).count v.val=
      (digits m t).count v.val+indicator v.val b.val+indicator v.val c.val := by
    rw [row_count,Finset.sum_range_succ,Finset.sum_range_succ]
    have old : (∑i∈Finset.range m,indicator v.val (row i))=(digits m t).count v.val := by
      rw [digits,row_count]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [row,if_pos (Finset.mem_range.mp hi)]
    rw [old]
    simp [row]
  rw [all,grow (m+2) v.val front full row prefix last,←prev,two_count,tail]
  omega

theorem actual_histogram {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d)
    (x y z : Fin 9) (hx : ∀i,e.site i≠x) (hy : ∀i,e.site i≠y) (hz : ∀i,e.site i≠z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (c : Fin 5) :
    pairCount d (e.colour c)=
      (triangle 6 (oldSlot 6 root)).count c.val+
      (digits 6 (radial e x)).count c.val+(digits 6 (radial e y)).count c.val+(digits 6 (radial e z)).count c.val+
      indicator c.val (inverseHue e (label d x y)).val+
      indicator c.val (inverseHue e (label d x z)).val+
      indicator c.val (inverseHue e (label d y z)).val :=
  (full_embedding_counts (threeEmbedding e x y z hx hy hz xy xz yz) c).symm.trans (counted _ _ _ _ _ _ _ _ c)

end Erdos132.NineMatchingStars
#print axioms Erdos132.NineMatchingStars.threeEmbedding
#print axioms Erdos132.NineMatchingStars.counted
#print axioms Erdos132.NineMatchingStars.actual_histogram
