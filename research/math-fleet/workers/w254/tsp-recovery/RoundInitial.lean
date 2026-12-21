import Header
import Initialize
import BoundScan
import RoundRegs

namespace OMA.TspRecovery
open OMA.S_mo_515627

def firstActive (tour : Bool) (n : Nat) : List Nat := List.range (n-(if tour then 1 else 0))
def firstOutput (tour : Bool) (n : Nat) : List Nat := if tour then [n-1] else []

theorem initialize_round (tour : Bool) (n : Nat) (hn : 3≤n) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat) : ∃ k≤25+6*n+n*(5+6*n), ∃ s a b,
    W254.Exec (program tour) (inputWeight n w) o limit k (initialRegisters n) s ∧
    AtRound tour n w true a b (firstActive tour n) (firstOutput tour n) s := by
  obtain ⟨i,h,header,cost,hreg⟩ := header_exec tour n (inputWeight n w) o limit
  let m := n-(if tour then 1 else 0)
  obtain ⟨u,init,uf⟩ := initialize_array tour (inputWeight n w) o limit h (n+64) m
    (by omega) hreg.address hreg.base hreg.active hreg.one hreg.unit hreg.index hreg.count
  have nu (r : Nat) (small : r<32) (c7 : r≠7) (c9 : r≠9) : u.natReg r=h.natReg r :=
    uf.controls r (by omega) c7 c9
  have n0 := (nu 0 (by decide) (by decide) (by decide)).trans hreg.size
  have n2 := (nu 2 (by decide) (by decide) (by decide)).trans hreg.one
  have r1 := (uf.realControls 1 (by decide)).trans hreg.unit
  have r2 := (uf.realControls 2 (by decide)).trans hreg.multiplier
  have r5 := (uf.realControls 5 (by decide)).trans hreg.boundSeed
  obtain ⟨t,scan,frame,at39,D,W⟩ := bound_scan tour n w o limit {u with pc:=26} rfl n0 n2 r5 r2 r1
  have nc (r : Nat) (small : r<32) (c7 : r≠7) (c8 : r≠8) (c9 : r≠9) : t.natReg r=h.natReg r :=
    (frame.natReg r c7 c8).trans (nu r small c7 c9)
  have rc (r : Nat) (c3 : r≠3) (c4 : r≠4) (c5 : r≠5) (c11 : r≠11) : t.realReg r=h.realReg r :=
    (frame.realReg r c4 c5 c11).trans (uf.realControls r c3)
  have mb : m≤n := Nat.sub_le .. 
  have hc : i≤20 := by cases tour <;> simp_all
  refine ⟨i+(6*m+1)+(n*(5+6*n)+4),by omega,t,t.natReg 16,t.natReg 15,
    (header.trans init).trans scan,at39,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (nc 0 (by decide) (by decide) (by decide) (by decide)).trans hreg.size
  · exact (nc 1 (by decide) (by decide) (by decide) (by decide)).trans hreg.zero
  · exact (nc 2 (by decide) (by decide) (by decide) (by decide)).trans hreg.one
  · exact (nc 3 (by decide) (by decide) (by decide) (by decide)).trans hreg.pivot
  · exact (nc 4 (by decide) (by decide) (by decide) (by decide)).trans hreg.base
  · exact (nc 5 (by decide) (by decide) (by decide) (by decide)).trans hreg.output
  · simpa [firstActive] using (nc 6 (by decide) (by decide) (by decide) (by decide)).trans hreg.active
  · have e := (nc 18 (by decide) (by decide) (by decide) (by decide)).trans hreg.emitted
    cases tour <;> simpa [firstOutput] using e
  · exact (nc 19 (by decide) (by decide) (by decide) (by decide)).trans hreg.firstQuery
  · exact (nc 20 (by decide) (by decide) (by decide) (by decide)).trans hreg.mode
  · exact (rc 1 (by decide) (by decide) (by decide) (by decide)).trans hreg.unit
  · simpa [firstActive,m] using (frame.realReg 3 (by decide) (by decide) (by decide)).trans uf.realCount
  · exact W
  · exact (rc 7 (by decide) (by decide) (by decide) (by decide)).trans hreg.pinScale
  · intro j hj
    have jm : j < m := by simpa [firstActive,m] using hj
    have e := (frame.natReg (n+64+j) (by omega) (by omega)).trans (uf.labels j jm)
    have hj' : j < (List.range m).length := by simpa [m] using jm
    simpa [labelAt,firstActive,m,List.getElem?_eq_getElem hj'] using e
  · intro j hj
    cases tour with
    | false => simp [firstOutput] at hj
    | true =>
      have j0 : j=0 := by simpa [firstOutput] using hj
      subst j
      have e := (frame.natReg (n+64+n) (by omega) (by omega)).trans
        ((uf.output (n+64+n) (by omega)).trans (hreg.pivotOutput rfl))
      simpa [firstOutput,labelAt] using e
  · cases tour <;> simp [firstActive,firstOutput] <;> omega

end OMA.TspRecovery
