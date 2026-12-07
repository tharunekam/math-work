import NineMatchingStars
import NinePhysicalTally

namespace Erdos132.NineMatchingTotal
open Erdos132.Coverage Erdos132.PatternRestriction Erdos132.NineExteriorGeometry Erdos132.NineHistogram
open Erdos132.RedMask Erdos132.NinePhysicalTally

private theorem list_mass (xs : List Nat) (bound : ∀a∈xs,a<5) :
    xs.count 0+xs.count 1+xs.count 2+xs.count 3+xs.count 4=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have q := bound x (List.mem_cons_self ..)
    have prev := ih (fun y mem => bound y (List.mem_cons_of_mem _ mem))
    have choices : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl <;> simp [List.count_cons] <;> omega

/-- Thirty-six is the exact count for any five-colour table on nine
vertices, using the canonical directed-off-diagonal division by two. -/
theorem sum36 (d : Colouring 9 5) :
    pairCount d 0+pairCount d 1+pairCount d 2+pairCount d 3+pairCount d 4=36 := by
  let slot (i j : Nat) := (d ⟨i%9,Nat.mod_lt _ (by decide)⟩ ⟨j%9,Nat.mod_lt _ (by decide)⟩).val
  have agree (i j : Fin 9) (_ : i<j) : (d i j).val=slot i.val j.val := by
    simp [slot,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
  have whole (c : Fin 5) := counted_triangle d c slot agree
  rw [whole 0,whole 1,whole 2,whole 3,whole 4]
  let xs := triangle 9 slot
  have valid (a : Nat) (mem : a∈xs) : a<5 := by
    obtain ⟨i,_,row⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,_,eq⟩ := List.mem_map.mp row
    exact eq ▸ (d _ _).isLt
  have size : xs.length=36 := rfl
  exact (list_mass xs valid).trans size

theorem exactly_ten (d : Colouring 9 5)
    (heavy : ∀i:Fin 5,i.val<3→10≤pairCount d i) (blue : pairCount d 3=3) (red : pairCount d 4=3) :
    ∀i:Fin 5,i.val<3→pairCount d i=10 := by
  have total := sum36 d
  have a := heavy 0 (by decide)
  have b := heavy 1 (by decide)
  have c := heavy 2 (by decide)
  intro i tiny
  have cases : i=0 ∨ i=1 ∨ i=2 := by
    have vals : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
    exact vals.elim (fun e => Or.inl (Fin.ext e)) (fun v => Or.inr (v.imp (fun e => Fin.ext e) (fun e => Fin.ext e)))
  rcases cases with rfl|rfl|rfl <;> omega

end Erdos132.NineMatchingTotal
#print axioms Erdos132.NineMatchingTotal.sum36
#print axioms Erdos132.NineMatchingTotal.exactly_ten
