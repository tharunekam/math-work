import Init
namespace RegisteredFirstOffsetCountsD20
local notation "ℕ" => Nat
local notation "ℤ" => Int

def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)

def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)

def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

def firstCount (i : Nat) : Nat :=
  ((offsets 36).filter (valid 36 (seedSt 36 i))).length

theorem ten_counts : (List.range' 25 10).map firstCount = [59, 60, 61, 62, 63, 64, 65, 66, 67, 68] := by
  decide +kernel

theorem count_635 : ((List.range' 25 10).map firstCount).sum = 635 := by
  rw [ten_counts]
  rfl

#print axioms ten_counts
#print axioms count_635
end RegisteredFirstOffsetCountsD20
