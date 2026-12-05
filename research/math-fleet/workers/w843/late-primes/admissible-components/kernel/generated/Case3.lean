import Component

/-! Normalized finite upper bound and a globally admissible attaining tuple. -/

namespace Fleet687.Component.Case3
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def wheel : List Nat := [3,5,7]
def primes : List Nat := [3,5,7]
def support : List Nat := ((List.range 105).map (fun i => 8+i)).filter
  (fun n => wheel.all (fun p => n % p != 0))
private def cert : Certificate := .bands [(8,47,20),(52,53,2),(58,97,20),(101,109,6)]

theorem upper_in_normalized_period : Bounded primes 3 39 support :=
  sound (cert := cert) (fuel := 1) (by decide +kernel)

private def tail : List Nat := [3,5,8,11,14,15,18,21,23,24,26,29,30,33,35,36,38,39]
private def omitted : List Nat := [0,0,0,1,0,2,0,6,0,1,0,9,0,6,0,1,0,10,0,6,0,1,0,2,0,2,0,1,0,2,0,1,0,1,0,2,0,4,0,1,0]

theorem attainable : ∃ xs : List Nat, Walk 3 0 xs ∧ 39 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  exact avoidsOdd_of_check (d := 39) (omitted := omitted) (by decide +kernel)

theorem upper {x : Nat} {xs : List Nat} (w : Walk 3 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 39 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  obtain ⟨r5, missing5⟩ := adm 5 (by decide +kernel)
  obtain ⟨r7, missing7⟩ := adm 7 (by decide +kernel)
  let translation : Nat := 97 + 70*(3-r3.val) + 21*(5-r5.val) + 15*(7-r7.val)
  have shift3 : (8+translation)%3 = (3-r3.val)%3 := by
    have eq : 8+translation = (3-r3.val)+3*(35 + 23*(3-r3.val) + 7*(5-r5.val) + 5*(7-r7.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift5 : (8+translation)%5 = (5-r5.val)%5 := by
    have eq : 8+translation = (5-r5.val)+5*(21 + 14*(3-r3.val) + 4*(5-r5.val) + 3*(7-r7.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift7 : (8+translation)%7 = (7-r7.val)%7 := by
    have eq : 8+translation = (7-r7.val)+7*(15 + 10*(3-r3.val) + 3*(5-r5.val) + 2*(7-r7.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 8) (period := 105)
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
  · have checkBarrier : support.all (fun n => decide (n+3 < 8+105)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper

#print axioms upper_in_normalized_period
#print axioms attainable

end Fleet687.Component.Case3
