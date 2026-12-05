import VariableShifts

namespace Green14Parallel

def repeatRows (mask width : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mask ||| (repeatRows mask width n <<< width)

theorem repeatRows_read (mask w l rows q : Nat) (lane : l < w) (bounded : mask < 2^w) :
    readLane (repeatRows mask w rows) w l q =
      (decide (q<rows) && mask.testBit l) := by
  induction rows generalizing q with
  | zero => simp [repeatRows, readLane]
  | succ n ih =>
    have expand : readLane (repeatRows mask w (n+1)) w l q =
       (readLane mask w l q || readLane (repeatRows mask w n <<< (1*w)) w l q) := by
      simp [repeatRows, readLane, Nat.testBit_or]
    rw [expand, readLeft _ _ _ _ _ lane]
    cases q with
    | zero => simp [readLane]
    | succ q =>
      have low : readLane mask w l (q+1) = false := by
        apply Nat.testBit_lt_two_pow
        have exp : w ≤ (q+1)*w+l := by rw [Nat.add_mul]; simp; omega
        exact Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide : 0 < 2) exp)
      simp [low, ih]

def routePlane (distance mask w rows : Nat) : Plane :=
  ⟨distance, repeatRows mask w rows, repeatRows ((2^w-1) ^^^ mask) w rows⟩

theorem routePlane_spec (k mask w l rows : Nat) (lane : l<w) (bounded : mask<2^w) :
    (routePlane k mask w rows).Routes w l rows (mask.testBit l) := by
  have complement : (2^w-1) ^^^ mask < 2^w :=
    Nat.xor_lt_two_pow (by have := Nat.two_pow_pos w; omega) bounded
  intro q
  constructor
  · exact repeatRows_read mask w l rows q lane bounded
  · change readLane (repeatRows ((2^w-1) ^^^ mask) w rows) w l q = _
    rw [repeatRows_read _ _ _ _ _ lane complement, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp [lane]

#print axioms repeatRows_read
#print axioms routePlane_spec
end Green14Parallel
