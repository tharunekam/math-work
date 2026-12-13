namespace Fleet661.CoupledPairs

def rotateDigit (d : ℤ × ℤ) : ℤ × ℤ := (-d.2,d.1)

def rotatePair (d : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (rotateDigit d.1, rotateDigit d.2)

theorem triangle_rotation_local :
    ((triangleDiffs false).filter (fun d => rotatePair d ∈ triangleDiffs false)).card = 1 ∧
    ((triangleDiffs false).filter (fun d => rotatePair d ∈ triangleDiffs true)).card = 0 ∧
    ((triangleDiffs true).filter (fun d => rotatePair d ∈ triangleDiffs false)).card = 0 ∧
    ((triangleDiffs true).filter (fun d => rotatePair d ∈ triangleDiffs true)).card = 12 := by decide

theorem line_vectors_twice (b : ℕ) :
    2*(Fleet661.MixedBisectors.parityCount 7 12 b).2 =
      (19:ℤ)^b-(-5:ℤ)^b := by
  simpa using Fleet661.MixedBisectors.parityCount_odd_twice 7 12 b

theorem triangle_vectors_twice (b : ℕ) :
    2*(Fleet661.MixedBisectors.parityCount 13 18 b).2 =
      (31:ℤ)^b-(-5:ℤ)^b := by
  simpa using Fleet661.MixedBisectors.parityCount_odd_twice 13 18 b

theorem triangle_rotatable_twice (b : ℕ) :
    2*(Fleet661.MixedBisectors.parityCount 1 12 b).2 =
      (13:ℤ)^b-(-11:ℤ)^b := by
  simpa using Fleet661.MixedBisectors.parityCount_odd_twice 1 12 b

end Fleet661.CoupledPairs
