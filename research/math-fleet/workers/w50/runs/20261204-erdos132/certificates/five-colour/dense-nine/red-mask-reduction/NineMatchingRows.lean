import DoubleTriangleCover
import NineMatchingTotal

namespace Erdos132.NineMatchingRows
open Finset Erdos132.RedMask Erdos132.NineHistogram Erdos132.DoubleMatchingCover

def findRow (w : Nat) : Radial := ⟨w,radialProfile 6 w,position w 4,position w 3⟩

theorem slot_count (n w : Nat) (a : Fin 5) :
    (digits n w).count a.val=((univ : Finset (Fin n)).filter (fun i => digit5 w i.val=a)).card := by
  classical
  rw [digits,row_count,Finset.sum_range,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases same : digit5 w i.val=a
  · simp [indicator,same]
  · have ne : (digit5 w i.val).val≠a.val := fun eq => same (Fin.ext eq)
    simp [indicator,same,ne]

theorem once (n w : Nat) (a : Fin 5) (unique : ∃!i : Fin n,digit5 w i.val=a) :
    (digits n w).count a.val=1 := by
  obtain ⟨i,hit,only⟩ := unique
  rw [slot_count]
  apply card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun h => only j h,fun eq => eq.symm ▸ hit⟩

theorem at_most_one (n w : Nat) (a : Fin 5)
    (unique : ∀i j : Fin n,digit5 w i.val=a → digit5 w j.val=a → i=j) :
    (digits n w).count a.val≤1 := by
  rw [slot_count]
  apply Finset.card_le_one_iff.mpr
  intro i hi j hj
  exact unique i j (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem position_cases (w : Nat) (a : Fin 5) :
    (position w a.val=6 ∧ ∀i : Fin 6,digit5 w i.val≠a) ∨
    ∃i : Fin 6,position w a.val=i.val ∧ digit5 w i.val=a := by
  let p := fun i => (digit5 w i).val==a.val
  cases found : (List.range 6).find? p with
  | none =>
    refine Or.inl ⟨?_,?_⟩
    · change ((List.range 6).find? p).getD 6=6
      rw [found]; rfl
    · intro i eq
      have no := List.find?_eq_none.mp found i.val (List.mem_range.mpr i.isLt)
      exact no (by simp [p,eq])
  | some k =>
    obtain ⟨kSmall,hit⟩ := And.intro (List.mem_range.mp (List.mem_of_find?_eq_some found)) (List.find?_some found)
    refine Or.inr ⟨⟨k,kSmall⟩,?_,Fin.ext (beq_iff_eq.mp hit)⟩
    change ((List.range 6).find? p).getD 6=k
    rw [found]; rfl

theorem position_of_present (w : Nat) (a : Fin 5) (i : Fin 6) (hit : digit5 w i.val=a)
    (only : ∀j : Fin 6,digit5 w j.val=a → j=i) : position w a.val=i.val := by
  rcases position_cases w a with ⟨_,no⟩|⟨j,loc,yes⟩
  · exact (no i hit).elim
  · exact loc.trans (congrArg Fin.val (only j yes))

theorem three_in_order (f : Fin 3→Nat) (inject : Function.Injective f) :
    ∃i j k : Fin 3,f i<f j ∧ f j<f k := by
  have a : f 0≠f 1 := inject.ne (by decide)
  have b : f 1≠f 2 := inject.ne (by decide)
  have c : f 0≠f 2 := inject.ne (by decide)
  by_cases h01 : f 0<f 1
  · by_cases h12 : f 1<f 2
    · exact ⟨0,1,2,h01,h12⟩
    · by_cases h02 : f 0<f 2
      · exact ⟨0,2,1,h02,by omega⟩
      · exact ⟨2,0,1,by omega,h01⟩
  · by_cases h02 : f 0<f 2
    · exact ⟨1,0,2,by omega,h02⟩
    · by_cases h12 : f 1<f 2
      · exact ⟨1,2,0,h12,by omega⟩
      · exact ⟨2,1,0,by omega,by omega⟩

end Erdos132.NineMatchingRows
#print axioms Erdos132.NineMatchingRows.slot_count
#print axioms Erdos132.NineMatchingRows.once
#print axioms Erdos132.NineMatchingRows.at_most_one
#print axioms Erdos132.NineMatchingRows.position_cases
#print axioms Erdos132.NineMatchingRows.three_in_order
