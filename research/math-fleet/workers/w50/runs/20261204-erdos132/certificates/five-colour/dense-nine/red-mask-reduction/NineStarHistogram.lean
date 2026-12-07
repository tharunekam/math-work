import NineHistogram
import RedSpokeTrial

namespace Erdos132.NineHistogram

open Erdos132.PatternRestriction Erdos132.NineExteriorGeometry Erdos132.NineStarLink
open Erdos132.RedMask Erdos132.Coverage Erdos132.FiveColourRejection

def oldSlot (n code i j : Nat) : Nat := (code/5^(edgePos n i j))%5
def digits (n w : Nat) : List Nat := (List.range n).map fun i => (digit5 w i).val

theorem one_count (n code w : Nat) (a : Fin 5) :
    pairCount (table (one n code w)) a=
      (triangle n (oldSlot n code)).count a.val+(digits n w).count a.val := by
  rw [counted_triangle _ a (fun i j => (labelAt (one n code w) i j).val) (fun _ _ _ => rfl)]
  change (triangle (n+1) _).count _=_
  apply grow n a.val (oldSlot n code) _ (fun i => (digit5 w i).val)
  · intro i j _ hj
    simp [one,labelAt,oldSlot,hj]
  · intro i hi
    simp [one,labelAt,digit5,hi]

theorem two_count (n code w z : Nat) (e a : Fin 5) :
    pairCount (table (two n code w z e)) a =
      (triangle n (oldSlot n code)).count a.val+(digits n w).count a.val+
      (digits n z).count a.val+indicator a.val e.val := by
  let first := fun i j => (labelAt (one n code w) i j).val
  let both := fun i j => (labelAt (two n code w z e) i j).val
  let row (i : Nat) := if i<n then (digit5 z i).val else e.val
  have interior (i j : Nat) (ij : i<j) (small : j<n+1) : both i j=first i j := by
    by_cases hj : j<n
    · simp [both,first,labelAt,one,two,hj]
    · have eq : j=n := by omega
      have hi : i<n := by omega
      simp [both,first,labelAt,one,two,eq,hi]
  have last (i : Nat) (small : i<n+1) : both i (n+1)=row i := by
    by_cases h : i<n
    · simp [both,row,labelAt,two,digit5,h]
    · simp [both,row,labelAt,two,h,Nat.mod_eq_of_lt e.isLt]
  have a1 := counted_triangle (table (one n code w)) a first (fun _ _ _ => rfl)
  have a2 := counted_triangle (table (two n code w z e)) a both (fun _ _ _ => rfl)
  have endRow : ((List.range (n+1)).map row).count a.val=(digits n z).count a.val+indicator a.val e.val := by
    rw [row_count,Finset.sum_range_succ]
    have middle : (∑i∈Finset.range n,indicator a.val (row i))=(digits n z).count a.val := by
      rw [digits,row_count]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [row,if_pos (Finset.mem_range.mp hi)]
    rw [middle]
    simp [row]
  change pairCount _ _=(triangle (n+2) both).count _ at a2
  change pairCount _ _=(triangle (n+1) first).count _ at a1
  rw [a2,grow (n+1) a.val first both row interior last,←a1,one_count,endRow]
  omega

theorem actual_seven_histogram {code : Nat} {d : Colouring 9 5}
    (e : Embedding (board 7 code) d) (x y : Fin 9) (xf : ∀i,e.site i≠x)
    (yf : ∀i,e.site i≠y) (xy : x≠y) (a : Fin 5) :
    pairCount d (e.colour a)=
      (triangle 7 (oldSlot 7 code)).count a.val+
      (digits 7 (radial e x)).count a.val+(digits 7 (radial e y)).count a.val+
      indicator a.val (inverseHue e (label d x y)).val :=
  (seven_full_counts e x y xf yf xy a).symm.trans (two_count _ _ _ _ _ a)

end Erdos132.NineHistogram
#print axioms Erdos132.NineHistogram.one_count
#print axioms Erdos132.NineHistogram.two_count
#print axioms Erdos132.NineHistogram.actual_seven_histogram
