import AnchorStep

namespace PentominoPhysical
open PentominoRowScan (Band merge free tile extend)

noncomputable def scanBand {n : Nat} (active : Slot n → Prop) (d k j holes : Nat) : Band :=
  let P := partialCover active d k j
  ⟨rowMask (d+2) k P ||| holes,rowMask (d+2) (k+1) P,rowMask (d+2) (k+2) P⟩

theorem footprint_rowMask {n d k j : Nat} {active : Slot n → Prop} {q : Slot n}
    (atQ : startsAt active k j q) (jd : j<d) (r : Nat) :
    rowMask (d+2) (k+r) (fun p => p∈footprint q) = rowOfSlot q r := by
  apply Nat.eq_of_testBit_eq
  intro y
  obtain ⟨_,qr,qc⟩ := atQ
  have iff : ((rowMask (d+2) (k+r) (fun p => p∈footprint q)).testBit y=true) ↔
      (rowOfSlot q r).testBit y=true := by
    rw [rowMask_bit,rowOfSlot_bit,qr]
    constructor
    · exact And.right
    · intro hp
      have hb := (column_bounds hp).2
      change y≤q.2.1.val+2 at hb
      exact ⟨by omega,hp⟩
  cases (rowMask (d+2) (k+r) (fun p => p∈footprint q)).testBit y <;>
    cases (rowOfSlot q r).testBit y <;> simp_all

theorem scanBand_empty {n d k j h : Nat} {active : Slot n → Prop}
    (empty : ¬∃ q, startsAt active k j q) :
    scanBand active d k (j+1) h=scanBand active d k j h := by
  have row (r : Nat) :
      rowMask (d+2) r (partialCover active d k (j+1)) =
        rowMask (d+2) r (partialCover active d k j) :=
    rowMask_congr _ _ (fun y => advance_empty empty (r,y))
  simp only [scanBand,row]

theorem scanBand_tile {n d k j h : Nat} {active : Slot n → Prop}
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    {q : Slot n} (pick : startsAt active k j q) (jd : j<d) :
    scanBand active d k (j+1) h =
      merge (scanBand active d k j h) (tile j (orientation q)) := by
  have row (r : Nat) :
      rowMask (d+2) (k+r) (partialCover active d k (j+1)) =
        rowMask (d+2) (k+r) (partialCover active d k j) ||| rowOfSlot q r := by
    rw [←footprint_rowMask pick jd r,←rowMask_union]
    apply rowMask_congr
    intro y
    exact advance_tile unique pick (k+r,y)
  have current := row 0
  simp only [Nat.add_zero] at current
  have shape := shape_of_slot q
  rw [pick.2.2] at shape
  simp only [scanBand,merge,shape,current,row 1,row 2]
  congr 1
  ac_rfl

theorem scanBand_free {n d k j h : Nat} {active : Slot n → Prop}
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    {q : Slot n} (pick : startsAt active k j q) (jd : j<d)
    (holes_clear : h &&& rowOfSlot q 0=0) :
    free (scanBand active d k j h) (tile j (orientation q))=true := by
  have clear (r : Nat) : rowMask (d+2) (k+r) (partialCover active d k j) &&&
        rowOfSlot q r=0 := by
    rw [←footprint_rowMask pick jd r]
    exact rowMask_disjoint _ _ _ _ (fun _ old => old_apart_tile unique pick old)
  have clear0 := clear 0
  simp only [Nat.add_zero] at clear0
  have shape := shape_of_slot q
  rw [pick.2.2] at shape
  simp [free,scanBand,shape,Nat.and_or_distrib_right,clear0,clear 1,clear 2,holes_clear]

theorem advance_scan {n d k j : Nat} {active : Slot n → Prop} (H : Nat × Nat → Prop)
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    (jd : j<d)
    (cover : ∀ y<d, H (k,y) ↔ ¬(earlier active d k (k,y) ∨ anchored active d k (k,y))) :
    ∃ c, extend j (scanBand active d k j (rowMask d k H)) c =
      some (scanBand active d k (j+1) (rowMask d k H)) := by
  classical
  let h := rowMask d k H
  have full : (scanBand active d k (j+1) h).current.testBit j=true := by
    change (rowMask (d+2) k (partialCover active d k (j+1)) ||| rowMask d k H).testBit j=true
    rw [Nat.testBit_or,Bool.or_eq_true,rowMask_bit,rowMask_bit]
    by_cases hh : H (k,j)
    · exact Or.inr ⟨jd,hh⟩
    · exact Or.inl ⟨by omega,current_available (Classical.not_not.mp (fun nh => hh ((cover j jd).mpr nh)))⟩
  by_cases existsQ : ∃ q, startsAt active k j q
  · obtain ⟨q,pick⟩ := existsQ
    have qcol := pick.2.2
    have hc : h &&& rowOfSlot q 0=0 := by
      rw [←footprint_rowMask pick jd 0,Nat.add_zero]
      apply Nat.eq_of_testBit_eq
      intro y
      by_cases inH : h.testBit y=true
      · obtain ⟨yd,hole⟩ := (rowMask_bit d k y H).mp inH
        have absent : (k,y)∉footprint q := by
          intro pq
          exact (cover y yd).mp hole (Or.inr ⟨q,pick.1,pick.2.1,by omega,pq⟩)
        have off : (rowMask (d+2) k (fun p => p∈footprint q)).testBit y=false := by
          cases bit : (rowMask (d+2) k (fun p => p∈footprint q)).testBit y
          · rfl
          · exact False.elim (absent ((rowMask_bit _ _ _ _).mp bit).2)
        simp [off]
      · have bit : h.testBit y=false := by cases hw : h.testBit y <;> simp_all
        simp [bit]
    refine ⟨some (orientation q),?_⟩
    have grows := scanBand_tile (h:=h) unique pick jd
    have freeQ := scanBand_free (h:=h) unique pick jd hc
    rw [grows] at full ⊢
    simp [extend,freeQ,full]
  · refine ⟨none,?_⟩
    have same := scanBand_empty (d:=d) (h:=h) existsQ
    rw [same] at full ⊢
    simp [extend,full]

end PentominoPhysical
#print axioms PentominoPhysical.footprint_rowMask
#print axioms PentominoPhysical.scanBand_free
#print axioms PentominoPhysical.advance_scan
