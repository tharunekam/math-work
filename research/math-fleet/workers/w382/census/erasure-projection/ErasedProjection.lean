import BalancedErasureCatalogue

namespace Erdos142Interval90.ErasedProjection

open FourTermInterval Erdos142Interval90.CrossingData

set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Both half masks read inward from an endpoint. A right bit at k selects
physical site 89-k. -/
def rightErasures (l r : Nat) : List (Nat × Nat) :=
  ((List.range 45).filter r.testBit).map (fun k => (l, r ^^^ 2^k))

def projected : List (Nat × Nat) :=
  catalogue.flatMap (fun w => rightErasures w.left w.right ++ rightErasures w.right w.left)

private def reverse90 (s : Nat → Bool) (i : Nat) := s (89-i)

private theorem free_reverse {s : Nat → Bool} (free : Free s 90) : Free (reverse90 s) 90 := by
  intro a d positive room h₀ h₁ h₂ h₃
  have eq₁ : 89-(a+3*d)+d=89-(a+2*d) := by omega
  have eq₂ : 89-(a+3*d)+2*d=89-(a+d) := by omega
  have eq₃ : 89-(a+3*d)+3*d=89-a := by omega
  exact free (89-(a+3*d)) d positive (by omega) h₃
    (by simpa only [reverse90,eq₁] using h₂)
    (by simpa only [reverse90,eq₂] using h₁)
    (by simpa only [reverse90,eq₃] using h₀)

private theorem mirrored (l r i : Nat) (inside : i < 90) : on r l (89-i) = on l r i := by
  by_cases early : i < 45
  · have late : ¬ 89-i < 45 := by omega
    simp only [on, if_neg late, if_pos early, show 89-(89-i)=i by omega]
  · have left : 89-i < 45 := by omega
    simp only [on, if_pos left, if_neg early]

private theorem retained {l r k i : Nat} (within : k < 45) (inside : i < 90)
    (elsewhere : i ≠ 89-k) (selected : on l r i = true) :
    on l (r ^^^ 2^k) i = true := by
  by_cases early : i < 45
  · simpa only [on, if_pos early] using selected
  · have ne : k ≠ 89-i := by omega
    simp only [on, if_neg early] at selected ⊢
    rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne ne, selected] <;> rfl

private theorem decode {l r : Nat} {b : Nat × Nat} (member : b ∈ rightErasures l r) :
    ∃ k, k < 45 ∧ b = (l, r ^^^ 2^k) := by
  obtain ⟨k, fits, eq⟩ := List.mem_map.mp member
  exact ⟨k, List.mem_range.mp (List.mem_filter.mp fits).1, eq.symm⟩

theorem after_erasure {b : Nat × Nat} (member : b ∈ projected) {s : Nat → Bool}
    (contains : ∀ i < 90, on b.1 b.2 i = true → s i = true) : ¬ Free s 90 := by
  obtain ⟨w, listed, side⟩ := List.mem_flatMap.mp member
  rcases List.mem_append.mp side with direct | flipped
  · obtain ⟨k, within, rfl⟩ := decode direct
    apply after_one_deletion listed (89-k)
    intro i inside away selected
    exact contains i inside (retained within inside away selected)
  · obtain ⟨k, within, rfl⟩ := decode flipped
    intro free
    apply after_one_deletion (s := reverse90 s) listed k ?_ (free_reverse free)
    intro i inside away selected
    have reflected : 89-i < 90 := by omega
    have good : on w.right w.left (89-i) = true := (mirrored w.left w.right i inside).trans selected
    exact contains (89-i) reflected (retained within reflected (by omega) good)

#print axioms after_erasure
end Erdos142Interval90.ErasedProjection
