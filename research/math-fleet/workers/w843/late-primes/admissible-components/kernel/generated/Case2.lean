import Component

/-! Normalized finite upper bound and a globally admissible attaining tuple. -/

namespace Fleet687.Component.Case2
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def wheel : List Nat := [3,5]
def primes : List Nat := [3,5]
def support : List Nat := ((List.range 15).map (fun i => 7+i)).filter
  (fun n => wheel.all (fun p => n % p != 0))
private def cert : Certificate := .bands [(7,8,2),(11,19,6)]

theorem upper_in_normalized_period : Bounded primes 2 8 support :=
  sound (cert := cert) (fuel := 1) (by decide +kernel)

private def tail : List Nat := [2,3,5,6,8]
private def omitted : List Nat := [0,0,0,1,0,4,0,4,0,1]

theorem attainable : ∃ xs : List Nat, Walk 2 0 xs ∧ 8 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  exact avoidsOdd_of_check (d := 8) (omitted := omitted) (by decide +kernel)

theorem upper {x : Nat} {xs : List Nat} (w : Walk 2 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 8 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  obtain ⟨r5, missing5⟩ := adm 5 (by decide +kernel)
  let translation : Nat := 8 + 10*(3-r3.val) + 6*(5-r5.val)
  have shift3 : (7+translation)%3 = (3-r3.val)%3 := by
    have eq : 7+translation = (3-r3.val)+3*(5 + 3*(3-r3.val) + 2*(5-r5.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift5 : (7+translation)%5 = (5-r5.val)%5 := by
    have eq : 7+translation = (5-r5.val)+5*(3 + 2*(3-r3.val) + 1*(5-r5.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 7) (period := 15)
  · intro n hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    simp [wheel] at hp
    rcases hp with rfl | rfl
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift3 r3.isLt (missing3 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift5 r5.isLt (missing5 n hn))
  · have checkBarrier : support.all (fun n => decide (n+2 < 7+15)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper

#print axioms upper_in_normalized_period
#print axioms attainable

end Fleet687.Component.Case2
