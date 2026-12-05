import Component

/-! Normalized finite upper bound and a globally admissible attaining tuple. -/

namespace Fleet687.Component.Case4
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def wheel : List Nat := [3,5,7]
def primes : List Nat := [3,5,7]
def support : List Nat := ((List.range 105).map (fun i => 52+i)).filter
  (fun n => wheel.all (fun p => n % p != 0))
private def cert : Certificate := .bands [(52,53,2),(58,152,46)]

theorem upper_in_normalized_period : Bounded primes 4 94 support :=
  sound (cert := cert) (fuel := 1) (by decide +kernel)

private def tail : List Nat := [1,3,6,9,10,13,15,16,18,21,24,25,28,31,34,36,39,43,45,48,49,51,55,58,60,64,66,69,70,73,76,78,79,81,84,88,90,91,93,94]
private def omitted : List Nat := [0,0,0,2,0,2,0,5,0,2,0,8,0,7,0,2,0,12,0,4,0,2,0,17,0,2,0,2,0,17,0,23,0,2,0,2,0,22,0,2,0,5,0,11,0,2,0,5,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,7,0,4,0,2,0,2]

theorem attainable : ∃ xs : List Nat, Walk 4 0 xs ∧ 94 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  exact avoidsOdd_of_check (d := 94) (omitted := omitted) (by decide +kernel)

theorem upper {x : Nat} {xs : List Nat} (w : Walk 4 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 94 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  obtain ⟨r5, missing5⟩ := adm 5 (by decide +kernel)
  obtain ⟨r7, missing7⟩ := adm 7 (by decide +kernel)
  let translation : Nat := 53 + 70*(3-r3.val) + 21*(5-r5.val) + 15*(7-r7.val)
  have shift3 : (52+translation)%3 = (3-r3.val)%3 := by
    have eq : 52+translation = (3-r3.val)+3*(35 + 23*(3-r3.val) + 7*(5-r5.val) + 5*(7-r7.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift5 : (52+translation)%5 = (5-r5.val)%5 := by
    have eq : 52+translation = (5-r5.val)+5*(21 + 14*(3-r3.val) + 4*(5-r5.val) + 3*(7-r7.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift7 : (52+translation)%7 = (7-r7.val)%7 := by
    have eq : 52+translation = (7-r7.val)+7*(15 + 10*(3-r3.val) + 3*(5-r5.val) + 2*(7-r7.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 52) (period := 105)
  · intro n hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    simp [wheel] at hp
    rcases hp with rfl | rfl | rfl
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift3 r3.isLt (missing3 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift5 r5.isLt (missing5 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift7 r7.isLt (missing7 n hn))
  · have checkBarrier : support.all (fun n => decide (n+4 < 52+105)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper

#print axioms upper_in_normalized_period
#print axioms attainable

end Fleet687.Component.Case4
