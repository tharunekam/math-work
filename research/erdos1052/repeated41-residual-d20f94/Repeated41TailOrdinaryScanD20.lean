/-! The two ordinary-prime progressions with the supplier-of-three restriction. Each block is an independent
kernel reduction of 2000 exact remainders; no external primality test is used. -/

namespace Repeated41TailOrdinaryScanD20

set_option exponentiation.threshold 3000
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def scan (step number offset : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (number % (step*(offset+k+1)+1) != 0) && scan step number offset k

private theorem scan_sound (step number offset size : Nat)
    (ok : scan step number offset size = true) (i : Nat) (hi : i < size) :
    number % (step*(offset+i+1)+1) ≠ 0 := by
  induction size with
  | zero => omega
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, bne_iff_ne] at ok
    by_cases eq : i = k
    · simpa [eq] using ok.1
    · exact ih ok.2 (by omega)

private def block (d b : Nat) := scan (12*d) (4^d+1) (2000*b) 2000
private theorem block2657_0 : block 2657 0 = true := by rfl
private theorem block2657_1 : block 2657 1 = true := by rfl
private theorem block2657_2 : block 2657 2 = true := by rfl
private theorem block2657_3 : block 2657 3 = true := by rfl
private theorem block2657_4 : block 2657 4 = true := by rfl
private theorem block2657_5 : block 2657 5 = true := by rfl
private theorem block2657_6 : block 2657 6 = true := by rfl
private theorem block2657_7 : block 2657 7 = true := by rfl
private theorem block2657_8 : block 2657 8 = true := by rfl
private theorem block2657_9 : block 2657 9 = true := by rfl
private theorem block2657_10 : block 2657 10 = true := by rfl
private theorem block2657_11 : block 2657 11 = true := by rfl
private theorem block2657_12 : block 2657 12 = true := by rfl
private theorem block2657_13 : block 2657 13 = true := by rfl
private theorem block2657_14 : block 2657 14 = true := by rfl
private theorem block2657_15 : block 2657 15 = true := by rfl
private theorem block2657_16 : block 2657 16 = true := by rfl
private theorem block2657_17 : block 2657 17 = true := by rfl
private theorem block2657_18 : block 2657 18 = true := by rfl
private theorem block2657_19 : block 2657 19 = true := by rfl
private theorem block2657_20 : block 2657 20 = true := by rfl
private theorem block2657_21 : block 2657 21 = true := by rfl
private theorem block2657_22 : block 2657 22 = true := by rfl
private theorem block2657_23 : block 2657 23 = true := by rfl
private theorem block2657_24 : block 2657 24 = true := by rfl
private theorem block2657_25 : block 2657 25 = true := by rfl
private theorem block2657_26 : block 2657 26 = true := by rfl
private theorem block2657_27 : block 2657 27 = true := by rfl
private theorem block2657_28 : block 2657 28 = true := by rfl
private theorem block2657_29 : block 2657 29 = true := by rfl
private theorem block2657_30 : block 2657 30 = true := by rfl
private theorem block2657_31 : block 2657 31 = true := by rfl
private theorem block2657_32 : block 2657 32 = true := by rfl
private theorem block2657_33 : block 2657 33 = true := by rfl
private theorem block2657_34 : block 2657 34 = true := by rfl
private theorem block2657_35 : block 2657 35 = true := by rfl
private theorem block2657_36 : block 2657 36 = true := by rfl
private theorem block2657_37 : block 2657 37 = true := by rfl
private theorem block2657_38 : block 2657 38 = true := by rfl
private theorem block2657_39 : block 2657 39 = true := by rfl
private theorem block2657_40 : block 2657 40 = true := by rfl
private theorem block2657_41 : block 2657 41 = true := by rfl
private theorem block2657_42 : block 2657 42 = true := by rfl
private theorem block2657_43 : block 2657 43 = true := by rfl
private theorem block2657_44 : block 2657 44 = true := by rfl
private theorem block2657_45 : block 2657 45 = true := by rfl
private theorem block2657_46 : block 2657 46 = true := by rfl
private theorem block2657_47 : block 2657 47 = true := by rfl
private theorem block2657_48 : block 2657 48 = true := by rfl
private theorem block2657_49 : block 2657 49 = true := by rfl

private theorem complete2657 : ∀ b, b < 50 → block 2657 b = true
  | 0, _ => block2657_0
  | 1, _ => block2657_1
  | 2, _ => block2657_2
  | 3, _ => block2657_3
  | 4, _ => block2657_4
  | 5, _ => block2657_5
  | 6, _ => block2657_6
  | 7, _ => block2657_7
  | 8, _ => block2657_8
  | 9, _ => block2657_9
  | 10, _ => block2657_10
  | 11, _ => block2657_11
  | 12, _ => block2657_12
  | 13, _ => block2657_13
  | 14, _ => block2657_14
  | 15, _ => block2657_15
  | 16, _ => block2657_16
  | 17, _ => block2657_17
  | 18, _ => block2657_18
  | 19, _ => block2657_19
  | 20, _ => block2657_20
  | 21, _ => block2657_21
  | 22, _ => block2657_22
  | 23, _ => block2657_23
  | 24, _ => block2657_24
  | 25, _ => block2657_25
  | 26, _ => block2657_26
  | 27, _ => block2657_27
  | 28, _ => block2657_28
  | 29, _ => block2657_29
  | 30, _ => block2657_30
  | 31, _ => block2657_31
  | 32, _ => block2657_32
  | 33, _ => block2657_33
  | 34, _ => block2657_34
  | 35, _ => block2657_35
  | 36, _ => block2657_36
  | 37, _ => block2657_37
  | 38, _ => block2657_38
  | 39, _ => block2657_39
  | 40, _ => block2657_40
  | 41, _ => block2657_41
  | 42, _ => block2657_42
  | 43, _ => block2657_43
  | 44, _ => block2657_44
  | 45, _ => block2657_45
  | 46, _ => block2657_46
  | 47, _ => block2657_47
  | 48, _ => block2657_48
  | 49, _ => block2657_49
  | b+50, h => by omega

private theorem block2659_0 : block 2659 0 = true := by rfl
private theorem block2659_1 : block 2659 1 = true := by rfl
private theorem block2659_2 : block 2659 2 = true := by rfl
private theorem block2659_3 : block 2659 3 = true := by rfl
private theorem block2659_4 : block 2659 4 = true := by rfl
private theorem block2659_5 : block 2659 5 = true := by rfl
private theorem block2659_6 : block 2659 6 = true := by rfl
private theorem block2659_7 : block 2659 7 = true := by rfl
private theorem block2659_8 : block 2659 8 = true := by rfl
private theorem block2659_9 : block 2659 9 = true := by rfl
private theorem block2659_10 : block 2659 10 = true := by rfl
private theorem block2659_11 : block 2659 11 = true := by rfl
private theorem block2659_12 : block 2659 12 = true := by rfl
private theorem block2659_13 : block 2659 13 = true := by rfl
private theorem block2659_14 : block 2659 14 = true := by rfl
private theorem block2659_15 : block 2659 15 = true := by rfl
private theorem block2659_16 : block 2659 16 = true := by rfl
private theorem block2659_17 : block 2659 17 = true := by rfl
private theorem block2659_18 : block 2659 18 = true := by rfl
private theorem block2659_19 : block 2659 19 = true := by rfl
private theorem block2659_20 : block 2659 20 = true := by rfl
private theorem block2659_21 : block 2659 21 = true := by rfl
private theorem block2659_22 : block 2659 22 = true := by rfl
private theorem block2659_23 : block 2659 23 = true := by rfl
private theorem block2659_24 : block 2659 24 = true := by rfl
private theorem block2659_25 : block 2659 25 = true := by rfl
private theorem block2659_26 : block 2659 26 = true := by rfl
private theorem block2659_27 : block 2659 27 = true := by rfl
private theorem block2659_28 : block 2659 28 = true := by rfl
private theorem block2659_29 : block 2659 29 = true := by rfl
private theorem block2659_30 : block 2659 30 = true := by rfl
private theorem block2659_31 : block 2659 31 = true := by rfl
private theorem block2659_32 : block 2659 32 = true := by rfl
private theorem block2659_33 : block 2659 33 = true := by rfl
private theorem block2659_34 : block 2659 34 = true := by rfl
private theorem block2659_35 : block 2659 35 = true := by rfl
private theorem block2659_36 : block 2659 36 = true := by rfl
private theorem block2659_37 : block 2659 37 = true := by rfl
private theorem block2659_38 : block 2659 38 = true := by rfl
private theorem block2659_39 : block 2659 39 = true := by rfl
private theorem block2659_40 : block 2659 40 = true := by rfl
private theorem block2659_41 : block 2659 41 = true := by rfl
private theorem block2659_42 : block 2659 42 = true := by rfl
private theorem block2659_43 : block 2659 43 = true := by rfl
private theorem block2659_44 : block 2659 44 = true := by rfl
private theorem block2659_45 : block 2659 45 = true := by rfl
private theorem block2659_46 : block 2659 46 = true := by rfl
private theorem block2659_47 : block 2659 47 = true := by rfl
private theorem block2659_48 : block 2659 48 = true := by rfl
private theorem block2659_49 : block 2659 49 = true := by rfl

private theorem complete2659 : ∀ b, b < 50 → block 2659 b = true
  | 0, _ => block2659_0
  | 1, _ => block2659_1
  | 2, _ => block2659_2
  | 3, _ => block2659_3
  | 4, _ => block2659_4
  | 5, _ => block2659_5
  | 6, _ => block2659_6
  | 7, _ => block2659_7
  | 8, _ => block2659_8
  | 9, _ => block2659_9
  | 10, _ => block2659_10
  | 11, _ => block2659_11
  | 12, _ => block2659_12
  | 13, _ => block2659_13
  | 14, _ => block2659_14
  | 15, _ => block2659_15
  | 16, _ => block2659_16
  | 17, _ => block2659_17
  | 18, _ => block2659_18
  | 19, _ => block2659_19
  | 20, _ => block2659_20
  | 21, _ => block2659_21
  | 22, _ => block2659_22
  | 23, _ => block2659_23
  | 24, _ => block2659_24
  | 25, _ => block2659_25
  | 26, _ => block2659_26
  | 27, _ => block2659_27
  | 28, _ => block2659_28
  | 29, _ => block2659_29
  | 30, _ => block2659_30
  | 31, _ => block2659_31
  | 32, _ => block2659_32
  | 33, _ => block2659_33
  | 34, _ => block2659_34
  | 35, _ => block2659_35
  | 36, _ => block2659_36
  | 37, _ => block2659_37
  | 38, _ => block2659_38
  | 39, _ => block2659_39
  | 40, _ => block2659_40
  | 41, _ => block2659_41
  | 42, _ => block2659_42
  | 43, _ => block2659_43
  | 44, _ => block2659_44
  | 45, _ => block2659_45
  | 46, _ => block2659_46
  | 47, _ => block2659_47
  | 48, _ => block2659_48
  | 49, _ => block2659_49
  | b+50, h => by omega

/-- Any divisor of the form `12*d*k+1` has progression index greater than 100000
when its index is positive. -/
theorem no_small_step {d k : Nat} (which : d = 2657 ∨ d = 2659)
    (positive : 1 ≤ k) (bound : k ≤ 100000) : ¬(12*d*k+1) ∣ 4^d+1 := by
  let j := k - 1
  let b := j / 2000
  let i := j % 2000
  have hb : b < 50 := by dsimp [b, j]; omega
  have hi : i < 2000 := Nat.mod_lt _ (by decide)
  have ok : block d b = true := by
    rcases which with rfl | rfl
    · exact complete2657 b hb
    · exact complete2659 b hb
  have neq := scan_sound (12*d) (4^d+1) (2000*b) 2000 ok i hi
  have eq : 2000*b + i + 1 = k := by dsimp [b, i, j]; omega
  rw [eq] at neq
  exact fun h => neq (Nat.mod_eq_zero_of_dvd h)

end Repeated41TailOrdinaryScanD20
#print axioms Repeated41TailOrdinaryScanD20.no_small_step
