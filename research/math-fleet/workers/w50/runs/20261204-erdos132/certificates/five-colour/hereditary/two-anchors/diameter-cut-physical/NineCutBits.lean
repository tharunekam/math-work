import NineCutCore
import Batteries.Data.Nat.Lemmas
import Mathlib.Tactic.FinCases

namespace Erdos132.NineCutBits

/-- Encode any symmetric graph in the normalized 4+3 layout. All 81
matrix entries are recovered, including the reflected triangle and loops. -/
theorem encode (g : Fin 9 → Fin 9 → Bool) (s : Bool)
    (sym : ∀ i j, g i j=g j i)
    (row0 : ∀ j : Fin 9, g 0 j = ((j.val == 1) || (j.val == 2)))
    (row1 : ∀ j : Fin 9, j≠0 → g 1 j=(j.val == (if s then 3 else 2)))
    (big : ∀ i j : Fin 9, 2≤i.val → i.val<6 → 2≤j.val → j.val<6 → g i j=false)
    (small : ∀ i j : Fin 9, 6≤i.val → 6≤j.val → g i j=false) :
    ∃ q : Fin 8192, ∀ i j : Fin 9, NineCut.adjacent q.val i.val j.val=g i j := by
  let f : Fin 13 → Bool := fun t =>
    if t.val=12 then s else
      g ⟨2+t.val/3,by omega⟩ ⟨6+t.val%3,by omega⟩
  let q : Fin 8192 := ⟨Nat.ofBits f,by simpa using Nat.ofBits_lt_two_pow f⟩
  have flag : q.val.testBit 12=s := by
    change (Nat.ofBits f).testBit 12=s
    simpa [f] using Nat.testBit_ofBits_lt f 12 (by decide)
  have bits (i : Fin 12) : q.val.testBit i.val =
      g ⟨2+i.val/3,by omega⟩ ⟨6+i.val%3,by omega⟩ := by
    change (Nat.ofBits f).testBit i.val=_
    have ne : i.val≠12 := by omega
    simpa [f,ne] using Nat.testBit_ofBits_lt f i.val (by omega)
  refine ⟨q,?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · change (((0:Nat) == 1) || ((0:Nat) == 2)) = g 0 0
    exact (row0 0).symm
  · change (((1:Nat) == 1) || ((1:Nat) == 2)) = g 0 1
    exact (row0 1).symm
  · change (((2:Nat) == 1) || ((2:Nat) == 2)) = g 0 2
    exact (row0 2).symm
  · change (((3:Nat) == 1) || ((3:Nat) == 2)) = g 0 3
    exact (row0 3).symm
  · change (((4:Nat) == 1) || ((4:Nat) == 2)) = g 0 4
    exact (row0 4).symm
  · change (((5:Nat) == 1) || ((5:Nat) == 2)) = g 0 5
    exact (row0 5).symm
  · change (((6:Nat) == 1) || ((6:Nat) == 2)) = g 0 6
    exact (row0 6).symm
  · change (((7:Nat) == 1) || ((7:Nat) == 2)) = g 0 7
    exact (row0 7).symm
  · change (((8:Nat) == 1) || ((8:Nat) == 2)) = g 0 8
    exact (row0 8).symm
  · change (((1:Nat) == 1) || ((1:Nat) == 2)) = g 1 0
    rw [←sym (0:Fin 9) (1:Fin 9)]
    exact (row0 1).symm
  · change ((1:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 1 1
    rw [flag]
    exact (row1 1 (by decide)).symm
  · change ((2:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 1 2
    rw [flag]
    exact (row1 2 (by decide)).symm
  · change ((3:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 1 3
    rw [flag]
    exact (row1 3 (by decide)).symm
  · change ((4:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 1 4
    rw [flag]
    exact (row1 4 (by decide)).symm
  · change ((5:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 1 5
    rw [flag]
    exact (row1 5 (by decide)).symm
  · change ((6:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 1 6
    rw [flag]
    exact (row1 6 (by decide)).symm
  · change ((7:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 1 7
    rw [flag]
    exact (row1 7 (by decide)).symm
  · change ((8:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 1 8
    rw [flag]
    exact (row1 8 (by decide)).symm
  · change (((2:Nat) == 1) || ((2:Nat) == 2)) = g 2 0
    rw [←sym (0:Fin 9) (2:Fin 9)]
    exact (row0 2).symm
  · change ((2:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 2 1
    rw [←sym (1:Fin 9) (2:Fin 9)]
    rw [flag]
    exact (row1 2 (by decide)).symm
  · change false = g 2 2
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 2 3
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 2 4
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 2 5
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change q.val.testBit 0 = g 2 6
    exact bits 0
  · change q.val.testBit 1 = g 2 7
    exact bits 1
  · change q.val.testBit 2 = g 2 8
    exact bits 2
  · change (((3:Nat) == 1) || ((3:Nat) == 2)) = g 3 0
    rw [←sym (0:Fin 9) (3:Fin 9)]
    exact (row0 3).symm
  · change ((3:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 3 1
    rw [←sym (1:Fin 9) (3:Fin 9)]
    rw [flag]
    exact (row1 3 (by decide)).symm
  · change false = g 3 2
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 3 3
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 3 4
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 3 5
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change q.val.testBit 3 = g 3 6
    exact bits 3
  · change q.val.testBit 4 = g 3 7
    exact bits 4
  · change q.val.testBit 5 = g 3 8
    exact bits 5
  · change (((4:Nat) == 1) || ((4:Nat) == 2)) = g 4 0
    rw [←sym (0:Fin 9) (4:Fin 9)]
    exact (row0 4).symm
  · change ((4:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 4 1
    rw [←sym (1:Fin 9) (4:Fin 9)]
    rw [flag]
    exact (row1 4 (by decide)).symm
  · change false = g 4 2
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 4 3
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 4 4
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 4 5
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change q.val.testBit 6 = g 4 6
    exact bits 6
  · change q.val.testBit 7 = g 4 7
    exact bits 7
  · change q.val.testBit 8 = g 4 8
    exact bits 8
  · change (((5:Nat) == 1) || ((5:Nat) == 2)) = g 5 0
    rw [←sym (0:Fin 9) (5:Fin 9)]
    exact (row0 5).symm
  · change ((5:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 5 1
    rw [←sym (1:Fin 9) (5:Fin 9)]
    rw [flag]
    exact (row1 5 (by decide)).symm
  · change false = g 5 2
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 5 3
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 5 4
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change false = g 5 5
    exact (big _ _ (by decide) (by decide) (by decide) (by decide)).symm
  · change q.val.testBit 9 = g 5 6
    exact bits 9
  · change q.val.testBit 10 = g 5 7
    exact bits 10
  · change q.val.testBit 11 = g 5 8
    exact bits 11
  · change (((6:Nat) == 1) || ((6:Nat) == 2)) = g 6 0
    rw [←sym (0:Fin 9) (6:Fin 9)]
    exact (row0 6).symm
  · change ((6:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 6 1
    rw [←sym (1:Fin 9) (6:Fin 9)]
    rw [flag]
    exact (row1 6 (by decide)).symm
  · change q.val.testBit 0 = g 6 2
    rw [←sym (2:Fin 9) (6:Fin 9)]
    exact bits 0
  · change q.val.testBit 3 = g 6 3
    rw [←sym (3:Fin 9) (6:Fin 9)]
    exact bits 3
  · change q.val.testBit 6 = g 6 4
    rw [←sym (4:Fin 9) (6:Fin 9)]
    exact bits 6
  · change q.val.testBit 9 = g 6 5
    rw [←sym (5:Fin 9) (6:Fin 9)]
    exact bits 9
  · change false = g 6 6
    exact (small _ _ (by decide) (by decide)).symm
  · change false = g 6 7
    exact (small _ _ (by decide) (by decide)).symm
  · change false = g 6 8
    exact (small _ _ (by decide) (by decide)).symm
  · change (((7:Nat) == 1) || ((7:Nat) == 2)) = g 7 0
    rw [←sym (0:Fin 9) (7:Fin 9)]
    exact (row0 7).symm
  · change ((7:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 7 1
    rw [←sym (1:Fin 9) (7:Fin 9)]
    rw [flag]
    exact (row1 7 (by decide)).symm
  · change q.val.testBit 1 = g 7 2
    rw [←sym (2:Fin 9) (7:Fin 9)]
    exact bits 1
  · change q.val.testBit 4 = g 7 3
    rw [←sym (3:Fin 9) (7:Fin 9)]
    exact bits 4
  · change q.val.testBit 7 = g 7 4
    rw [←sym (4:Fin 9) (7:Fin 9)]
    exact bits 7
  · change q.val.testBit 10 = g 7 5
    rw [←sym (5:Fin 9) (7:Fin 9)]
    exact bits 10
  · change false = g 7 6
    exact (small _ _ (by decide) (by decide)).symm
  · change false = g 7 7
    exact (small _ _ (by decide) (by decide)).symm
  · change false = g 7 8
    exact (small _ _ (by decide) (by decide)).symm
  · change (((8:Nat) == 1) || ((8:Nat) == 2)) = g 8 0
    rw [←sym (0:Fin 9) (8:Fin 9)]
    exact (row0 8).symm
  · change ((8:Nat) == (if q.val.testBit 12 then 3 else 2)) = g 8 1
    rw [←sym (1:Fin 9) (8:Fin 9)]
    rw [flag]
    exact (row1 8 (by decide)).symm
  · change q.val.testBit 2 = g 8 2
    rw [←sym (2:Fin 9) (8:Fin 9)]
    exact bits 2
  · change q.val.testBit 5 = g 8 3
    rw [←sym (3:Fin 9) (8:Fin 9)]
    exact bits 5
  · change q.val.testBit 8 = g 8 4
    rw [←sym (4:Fin 9) (8:Fin 9)]
    exact bits 8
  · change q.val.testBit 11 = g 8 5
    rw [←sym (5:Fin 9) (8:Fin 9)]
    exact bits 11
  · change false = g 8 6
    exact (small _ _ (by decide) (by decide)).symm
  · change false = g 8 7
    exact (small _ _ (by decide) (by decide)).symm
  · change false = g 8 8
    exact (small _ _ (by decide) (by decide)).symm

end Erdos132.NineCutBits
#print axioms Erdos132.NineCutBits.encode
