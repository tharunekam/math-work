import Init

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace A154258.Five

def ordinary : List Nat := [1,2,3,5,8,13,21,34,55,89,144,233,377,610,987]

def squares : List Nat := [1,4,9,25,64,169,441]

def shifts : List Nat := ordinary.flatMap fun a => squares.map fun b => a+b

def five (x : Nat) : Bool :=
  shifts.contains (x+1) && shifts.contains (x+2) &&
    shifts.contains (x+3) && shifts.contains (x+4)

/-- The list is deliberately left undeduplicated, so this checks all 105 sums directly. -/
theorem exact_table : shifts.filter five = [2,3] := by decide

theorem mem_shifts {a b : Nat} (ha : a ∈ ordinary) (hb : b ∈ squares) : a+b ∈ shifts := by
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem only_starts {x : Nat} (hits : ∀ i, i < 5 → x+i ∈ shifts) : x=2 ∨ x=3 := by
  have h0 : x ∈ shifts := by simpa using hits 0 (by decide)
  have h1 := hits 1 (by decide)
  have h2 := hits 2 (by decide)
  have h3 := hits 3 (by decide)
  have h4 := hits 4 (by decide)
  have pass : five x = true := by simp [five,h1,h2,h3,h4]
  have row := List.mem_filter.mpr (And.intro h0 pass)
  rw [exact_table] at row
  simpa using row

#print axioms exact_table
#print axioms only_starts

end A154258.Five
