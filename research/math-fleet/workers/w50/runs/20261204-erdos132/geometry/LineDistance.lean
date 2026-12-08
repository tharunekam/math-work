import Init

namespace Erdos132.LineDistance
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-- A bit marks a site at the single shared nonintegral distance. Two marked
sites and every adjacent pair of unmarked sites have the same projection sum. -/
def projectionSums (mask : Nat) : List Nat :=
  (List.range 6).flatMap fun i =>
    ((List.range 6).filter fun j =>
      i < j && ((mask.testBit i && mask.testBit j) ||
        (!mask.testBit i && !mask.testBit j && j == i+1))).map (fun j => i+j)

def commonProjection (mask : Nat) : Bool :=
  let sums := projectionSums mask
  sums.all fun a => sums.all fun b => a == b

theorem six_projection_masks :
    (List.range 64).filter commonProjection = [18] := by decide

theorem projection_of_six (mask : Nat) (bound : mask < 64) (physical : commonProjection mask = true) :
    mask = 18 := by
  have h : mask ∈ (List.range 64).filter commonProjection :=
    List.mem_filter.mpr ⟨List.mem_range.mpr bound, physical⟩
  rw [six_projection_masks] at h
  simpa using h

theorem middle_projection : projectionSums 18 = [5,5] := by decide

theorem square_mod_four (m : Nat) : m*m%4 = 0 ∨ m*m%4 = 1 := by
  have h := Nat.mul_mod m m 4
  have small : m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 := by omega
  rcases small with q|q|q|q <;> simp [q] at h <;> omega

theorem no_difference_six (m n : Nat) : m*m ≠ n*n+6 := by
  have hm := square_mod_four m
  have hn := square_mod_four n
  omega

/-- At the only possible mask the two squared integer radii would differ by six. -/
theorem six_obstruction (mask : Nat) (bound : mask < 64)
    (physical : commonProjection mask = true)
    (midpoint_distances : mask = 18 → ∃ m n : Nat, m*m = n*n+6) : False := by
  obtain ⟨m,n,h⟩ := midpoint_distances (projection_of_six mask bound physical)
  exact no_difference_six m n h

/-- Doubled pair budget when a line contains n−4 sites with n=t+11. -/
theorem near_line_budget (t : Nat) :
    (t+11)*(t+10) < 2*((t+5)*(t+12)+1) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

#print axioms six_projection_masks
#print axioms projection_of_six
#print axioms no_difference_six
#print axioms six_obstruction
#print axioms near_line_budget
end Erdos132.LineDistance
