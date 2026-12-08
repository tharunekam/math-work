import GramCertificateAlignment
import GramRootCouplingSoundness
import GramProjectionTreeSoundness
import GramRealizationProjection

namespace Erdos132.GramProjection
open Erdos132.RoundedInterval
open Erdos132.RealRootCover (atIndex)

private theorem getD_fin {α : Type} (l : List α) (i : Fin l.length) (fallback : α) :
    l.getD i.val fallback = l.get i := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt]

private theorem atIndex_getD {α : Type} (l : List α) (j : Nat) (a t : α)
    (hit : atIndex l j=some a) : l.getD j t=a := by
  induction l generalizing j with
  | nil => cases j <;> simp [atIndex] at hit
  | cons u v ih =>
    cases j with
    | zero => exact Option.some.inj hit
    | succ j => exact ih j hit

/-- The independent real-root witnesses form one leaf in the very same
assignment tree certified by the integer projection computation. -/
theorem select_physical_ranges (P : Packet) (r : RealRootCover.Packet) (ν : Nat → ℝ)
    (rp : RealRootCover.valid r=true) (pp : valid P=true) (den : r.den=P.den)
    (bs : P.bays=(rootCells r).map toBay) (unit : ν 0=1)
    (distinct : ∀ i j, i<P.k → j<P.k → i≠j → ν i≠ν j)
    (witness : ∀ j, j+1<P.k → ∃ c ∈ r.cells, c.isBay=true ∧
      (c.lo:ℝ)≤r.den*ν (j+1) ∧ r.den*ν (j+1)<(c.hi:ℝ) ∧
      atIndex c.exclusions j=some 0 ∧ RealRootCover.val (ν (j+1)) r.carrier=0) :
    ∃ selected : List Nat, accepts P selected=true ∧
      ∀ k, k<P.k → Rep P.den ((radiiOf P selected).getD k zero) (ν k) := by
  classical
  let n:=P.k-1
  let cells:=rootCells r
  have limits : 0<P.den ∧ 1<P.k ∧ P.k≤5 := of_decide_eq_true (Bool.and_eq_true_iff.mp pp).1
  have pick (i : Fin n) : ∃ j : Fin cells.length,
      (((cells.get j).lo:ℝ)≤r.den*ν (i.val+1) ∧ r.den*ν (i.val+1)<((cells.get j).hi:ℝ)) ∧
      atIndex (cells.get j).exclusions i.val=some 0 ∧ RealRootCover.val (ν (i.val+1)) r.carrier=0 := by
    obtain ⟨c,mem,bay,lo,hi,f,z⟩:=witness i.val (by have h:=i.isLt; dsimp [n] at h; omega)
    have cm : c∈cells := List.mem_filter.mpr ⟨mem,bay⟩
    obtain ⟨j,eq⟩:=List.mem_iff_get.mp cm
    exact ⟨j,by rw [eq]; exact ⟨⟨lo,hi⟩,f,z⟩⟩
  choose J bounds flag root using pick
  have inject : Function.Injective J := by
    intro i j eq
    by_contra ne
    have owner : cells.get (J i)∈r.cells ∧ (cells.get (J i)).isBay=true :=
      List.mem_filter.mp (List.get_mem cells (J i))
    have hi:=bounds i
    have hj:=bounds j
    rw [←eq] at hj
    apply GramRootCoupling.no_shared_bay r rp _ owner.1 owner.2 (ν (i.val+1)) (ν (j.val+1))
      (distinct _ _ (by have h:=i.isLt; dsimp [n] at h; omega)
        (by have h:=j.isLt; dsimp [n] at h; omega)
        (by intro e; apply ne; apply Fin.ext; omega)) hi hj (root i) (root j)
  let s:=List.ofFn (fun i=> (J i).val)
  have len : s.length=n := List.length_ofFn
  have sel (i : Fin n) : s[i.val]'(len.symm ▸ i.isLt) = (J i).val := by
    simp [s,List.getElem_ofFn]
  have computed (i : Fin n) : P.bays.getD (J i).val ⟨0,0,[]⟩=toBay (cells.get (J i)) := by
    rw [bs]
    simp [cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (J i).isLt]
  have accepted : accepts P s=true := by
    have tree : cover P s.length []=true := by
      simpa only [len] using (Bool.and_eq_true_iff.mp pp).2
    apply (by simpa using (cover_append P [] s tree) :
      (∀ i : Fin s.length, s[i] ∈ choices P i.val (s.take i.val)) → accepts P s=true)
    intro i
    let t : Fin n:=⟨i.val,len ▸ i.isLt⟩
    have selected : s[i]=(J t).val:=sel t
    rw [selected]
    apply List.mem_filter.mpr
    have bound : (J t).val<P.bays.length := by simpa [bs,cells] using (J t).isLt
    refine ⟨List.mem_range.mpr bound,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · apply decide_eq_true
      intro member
      obtain ⟨j,hj,e⟩:=List.mem_take_iff_getElem.mp member
      have earlier : j<i.val := (Nat.lt_min.mp hj).1
      let v : Fin n := ⟨j,len ▸ (Nat.lt_min.mp hj).2⟩
      have eq : (J v).val=(J t).val := (sel v).symm.trans e
      have et := inject (Fin.ext eq)
      have ej := congrArg Fin.val et
      exact (Nat.ne_of_lt earlier) ej
    · rw [computed]
      have w := atIndex_getD _ _ _ 1 (flag t)
      simpa only [toBay,t,w,beq_self_eq_true] 
  refine ⟨s,accepted,?_⟩
  intro k hk
  cases k with
  | zero => simpa [radiiOf,unit] using one_rep P.den
  | succ j =>
    let i : Fin n:=⟨j,by dsimp [n]; omega⟩
    let f := fun k=> let b:=P.bays.getD k ⟨0,0,[]⟩; whole b.lower b.upper
    have js : j<s.length := len.symm ▸ i.isLt
    have mapped : (s.map f).getD j zero=f ((J i).val) := by
      have jb : j<(s.map f).length := by simpa using js
      rw [getD_fin (s.map f) ⟨j,jb⟩ zero]
      change (s.map f)[j]=f ((J i).val)
      rw [List.getElem_map,sel i]
    change Rep P.den ((s.map f).getD j zero) (ν (j+1))
    rw [mapped]
    dsimp only [f]
    rw [computed]
    apply whole_rep
    exact ⟨by simpa only [den] using (bounds i).1,by simpa only [den] using (bounds i).2.le⟩

end Erdos132.GramProjection
#print axioms Erdos132.GramProjection.select_physical_ranges
