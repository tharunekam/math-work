import FastCover
import Extrema

namespace Erdos142Interval90.AdjacentHalves
open FourTermInterval FourTermInterval.AffineCover FourTermInterval.Extrema

def bounds : List (Nat × Nat) := [(4,3),(12,8),(18,11),(24,14)]

def sites (m : Nat) (selected : Bool) : List Nat :=
  (List.range 45).filter (fun i => m.testBit i == selected)

def checked (m : Nat) (t : Certificate) : Bool :=
  fastCheck 90 40 bounds t (sites m true) (sites m false)

theorem on_sites {s : Nat → Bool} {m : Nat} (hm : mask s 0 45 = m) {b : Bool} {i : Nat}
    (h : i ∈ sites m b) : s i = b := by
  obtain ⟨small,bit⟩ := List.mem_filter.mp h
  have hi := List.mem_range.mp small
  have relation := mask_testBit s 0 45 i hi
  rw [hm, Nat.zero_add] at relation
  exact relation.symm.trans (beq_iff_eq.mp bit)

theorem one {s : Nat → Bool} {m : Nat} (bs : BankSound bounds) (free : Free s 90)
    (hm : mask s 0 45 = m) (t : Certificate) (verified : checked m t = true) :
    count s 0 90 ≤ 40 := by
  apply sound bs free t (sites m true) (sites m false) (fun _ h => on_sites hm h) (fun _ h => on_sites hm h)
  exact (fastCheck_eq _ _ _ _ _ _).symm.trans verified

def valid (rows : List (Nat × Certificate)) : Bool :=
  rows.all (fun row => checked row.1 row.2)

theorem group {rows : List (Nat × Certificate)} (verified : valid rows = true)
    {s : Nat → Bool} (bs : BankSound bounds) (free : Free s 90)
    (member : mask s 0 45 ∈ rows.map Prod.fst) : count s 0 90 ≤ 40 := by
  obtain ⟨⟨m,t⟩,inRows,hm⟩ := List.mem_map.mp member
  exact one bs free hm.symm t (List.all_eq_true.mp verified (m,t) inRows)

#print axioms one
#print axioms group
end Erdos142Interval90.AdjacentHalves
