import Component

/-! Normalized finite upper bound and a globally admissible attaining tuple. -/

namespace Fleet687.Component.Case1
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def wheel : List Nat := [3]
def primes : List Nat := [3]
def support : List Nat := ((List.range 3).map (fun i => 4+i)).filter
  (fun n => wheel.all (fun p => n % p != 0))
private def cert : Certificate := .bands [(4,5,2)]

theorem upper_in_normalized_period : Bounded primes 1 1 support :=
  sound (cert := cert) (fuel := 1) (by decide +kernel)

private def tail : List Nat := [1]
private def omitted : List Nat := [0,0,0]

theorem attainable : ∃ xs : List Nat, Walk 1 0 xs ∧ 1 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  exact avoidsOdd_of_check (d := 1) (omitted := omitted) (by decide +kernel)

theorem upper {x : Nat} {xs : List Nat} (w : Walk 1 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 1 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  let translation : Nat := 2 + 1*(3-r3.val)
  have shift3 : (4+translation)%3 = (3-r3.val)%3 := by
    have eq : 4+translation = (3-r3.val)+3*(2 + 0*(3-r3.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 4) (period := 3)
  · intro n hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    simp [wheel] at hp
    rcases hp with rfl
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift3 r3.isLt (missing3 n hn))
  · have checkBarrier : support.all (fun n => decide (n+1 < 4+3)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper

#print axioms upper_in_normalized_period
#print axioms attainable

end Fleet687.Component.Case1
