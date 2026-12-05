import FleetHelpers.DegreeStarTable

namespace FleetHelpers.DegreeBitmap

open FleetHelpers.DegreeCertificate FleetHelpers.DegreeStarTable

/-- Natural-number bitmap of a list of positions. Repeated positions are harmless. -/
def bits : List Nat → Nat
  | [] => 0
  | i :: is => 2^i ||| bits is

@[simp] theorem bit_iff (xs : List Nat) (i : Nat) :
    (bits xs).testBit i = decide (i ∈ xs) := by
  induction xs with
  | nil => simp [bits]
  | cons a l ih =>
    by_cases h : a = i
    · subst a
      simp [bits]
    · have ne : i ≠ a := Ne.symm h
      simp [bits, h, ne, ih]

def countBits (size mask : Nat) : Nat :=
  ((List.range size).filter mask.testBit).length

theorem degree_eq (size mask : Nat) (positions : List Nat) :
    degreeCount size mask positions = countBits size (bits positions &&& mask) := by
  have h : (fun i => decide (i ∈ positions) && mask.testBit i) = (bits positions &&& mask).testBit := by
    funext i
    simp only [Nat.testBit_and, bit_iff]
  exact congrArg (fun f => ((List.range size).filter f).length) h

def pack (rows : List (List Nat × List Nat)) : List (List Nat × Nat) :=
  rows.map fun p => (p.1, bits p.2)

def cuts (rows : List (List Nat × Nat)) (size mask want : Nat) : List DegreeCut :=
  rows.map fun row => ⟨row.1, want - countBits size (row.2 &&& mask)⟩

theorem cuts_eq (rows : List (List Nat × List Nat)) (size mask want : Nat) :
    cutsWith rows size mask want = cuts (pack rows) size mask want := by
  simp only [cutsWith, cuts, pack, List.map_map, Function.comp_def, degree_eq]

end FleetHelpers.DegreeBitmap
