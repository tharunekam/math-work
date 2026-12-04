import OMAStatements.S_oeis_a401119
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Packed characteristic-two ring arithmetic and pure numeric witness predicate. -/

namespace MathFleet.W23.A401119

section

variable {R : Type*} [CommRing R]

def packedValue (z : R) : ℕ → ℕ → R
  | 0, _ => 0
  | w+1, a => (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)

theorem packed_value_congr (z : R) (w a b : ℕ)
    (h : ∀ i < w, a.testBit i = b.testBit i) : packedValue z w a = packedValue z w b := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2) =
      (if b.testBit 0 then 1 else 0) + z * packedValue z w (b/2)
    rw [h 0 (Nat.zero_lt_succ w), ih (a/2) (b/2) (fun i hi => by
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact h (i+1) (by omega))]

theorem packed_value_mod (z : R) (w a : ℕ) :
    packedValue z w (a % 2 ^ w) = packedValue z w a := by
  apply packed_value_congr
  intro i hi
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

theorem packed_value_zero (z : R) (w : ℕ) : packedValue z w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [packedValue, ih]

theorem packed_value_one (z : R) {w : ℕ} (hw : 0 < w) : packedValue z w 1 = 1 := by
  cases w with
  | zero => omega
  | succ w => simp [packedValue, packed_value_zero]

theorem packed_value_xor (z : R) (h2 : (1:R)+1=0) (w a b : ℕ) :
    packedValue z w (a ^^^ b) = packedValue z w a + packedValue z w b := by
  induction w generalizing a b with
  | zero => simp [packedValue]
  | succ w ih =>
    have hbit (x y : Bool) : (if x ^^ y then (1:R) else 0) =
        (if x then 1 else 0) + (if y then 1 else 0) := by
      cases x <;> cases y <;> simp_all
    simp only [packedValue, Nat.testBit_xor, Nat.xor_div_two, ih, hbit, mul_add]
    ring

theorem packed_value_high (z : R) (w a : ℕ) :
    packedValue z (w+1) a = packedValue z w a + (if a.testBit w then z^w else 0) := by
  induction w generalizing a with
  | zero => simp [packedValue]
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z (w+1) (a/2) =
      ((if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)) +
        (if a.testBit (w+1) then z^(w+1) else 0)
    rw [ih, Nat.testBit_add_one, pow_succ]
    cases (a/2).testBit w <;> simp
    ring

def packedX (w red a : ℕ) : ℕ :=
  ((a*2) ^^^ (if (a*2).testBit w then red else 0)) % 2^w

theorem packed_value_X (z : R) (h2 : (1:R)+1=0) (w red a : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedX w red a) = z * packedValue z w a := by
  have hs : packedValue z (w+1) (a*2) = z * packedValue z w a := by
    simp [packedValue, Nat.testBit_zero]
  rw [packedX, packed_value_mod, packed_value_xor z h2, ← hs, packed_value_high]
  cases (a*2).testBit w <;> simp [hz, packed_value_zero]

def packedMulAux (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => (if b.testBit 0 then a else 0) ^^^ packedX w red (packedMulAux w red a k (b/2))

theorem packed_mul_aux_sound (z : R) (h2 : (1:R)+1=0) (w red a k b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMulAux w red a k b) = packedValue z w a * packedValue z k b := by
  induction k generalizing b with
  | zero => simp [packedMulAux, packedValue, packed_value_zero]
  | succ k ih =>
    rw [packedMulAux, packed_value_xor z h2, packed_value_X z h2 w red _ hz, ih]
    change packedValue z w (if b.testBit 0 then a else 0) +
      z * (packedValue z w a * packedValue z k (b/2)) =
      packedValue z w a * ((if b.testBit 0 then 1 else 0) + z * packedValue z k (b/2))
    cases b.testBit 0 <;> simp [packed_value_zero] <;> ring

def packedMul (w red a b : ℕ) : ℕ := packedMulAux w red a w b % 2^w

theorem packed_mul_sound (z : R) (h2 : (1:R)+1=0) (w red a b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMul w red a b) = packedValue z w a * packedValue z w b := by
  rw [packedMul, packed_value_mod, packed_mul_aux_sound z h2 w red a w b hz]

def packedPow (w red a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, d =>
    let p := packedPow w red a k (d/2)
    let sq := packedMul w red p p
    if d % 2 = 1 then packedMul w red sq a else sq

theorem packed_pow_sound (z : R) (h2 : (1:R)+1=0) {w : ℕ} (hw : 0 < w) (red a k d : ℕ)
    (hz : z^w = packedValue z w red) (hd : d < 2^k) :
    packedValue z w (packedPow w red a k d) = packedValue z w a ^ d := by
  induction k generalizing d with
  | zero =>
    have hd0 : d=0 := by simpa using hd
    simp [packedPow, hd0, packed_value_one z hw]
  | succ k ih =>
    have hdiv : d/2 < 2^k := by
      rw [pow_succ] at hd
      omega
    have he := ih (d/2) hdiv
    have hpow : (packedValue z w a ^ (d/2)) * (packedValue z w a ^ (d/2)) =
        packedValue z w a ^ (d/2+d/2) := (pow_add _ _ _).symm
    by_cases h : d%2=1
    · simp only [packedPow, h, if_true, packed_mul_sound z h2 w red _ _ hz, he, hpow,
        ← pow_succ]
      congr 1
      omega
    · have hh : d/2+d/2=d := by omega
      simp only [packedPow, h, if_false, packed_mul_sound z h2 w red _ _ hz, he, hpow, hh]

end

section

def packedDifference (w red k d x : ℕ) : ℕ :=
  (packedPow w red (x ^^^ 1) k d) ^^^ (packedPow w red x k d)

def packedPairInputs (xs : List ℕ) : List ℕ := xs.flatMap (fun x => [x, x ^^^ 1])

def packedCollisionCheck (w red k d b : ℕ) (xs : List ℕ) : Bool :=
  decide (d < 2^k) && (((packedPairInputs xs).toFinset.card == 6) &&
    xs.all (fun x => decide (x < 2^w) && (decide ((x ^^^ 1) < 2^w) &&
      (packedDifference w red k d x == b))))

end

section

def archived24RowCheck (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (d, _, b, x, y, z) := row
  packedCollisionCheck 24 27 24 d b [x,y,z]

end

end MathFleet.W23.A401119
