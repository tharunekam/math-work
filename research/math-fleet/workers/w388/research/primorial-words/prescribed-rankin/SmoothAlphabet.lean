import Init.Omega

namespace W388SmoothAlphabet

/-- Exponents correspond to increasingly ranked allowable primes. The index
    explicitly records which label a recursive call is about to use. -/
def encode (label : Nat → Nat) (start : Nat) : List Nat → Nat
  | [] => 1
  | e :: es => (label start) ^ e * encode label (start + 1) es

theorem encode_monotone {lower upper : Nat → Nat} (h : ∀ i, lower i ≤ upper i)
    (es : List Nat) (start : Nat) : encode lower start es ≤ encode upper start es := by
  induction es generalizing start with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (h start) e) (ih (start + 1))

theorem encoded_word_stays_below {lower upper : Nat → Nat} (h : ∀ i, lower i ≤ upper i)
    (es : List Nat) (start limit : Nat) (fits : encode upper start es ≤ limit) :
    encode lower start es ≤ limit :=
  Nat.le_trans (encode_monotone h es start) fits

/-- Count occurrences among the supplied finite exponent words. Unique
    factorization is used in the paper to choose one word for each integer. -/
def boundedCount (label : Nat → Nat) (limit : Nat) : List (List Nat) → Nat
  | [] => 0
  | es :: rest => (if encode label 0 es ≤ limit then 1 else 0) + boundedCount label limit rest

theorem rank_compression_count {lower upper : Nat → Nat} (h : ∀ i, lower i ≤ upper i)
    (limit : Nat) (words : List (List Nat)) :
    boundedCount upper limit words ≤ boundedCount lower limit words := by
  induction words with
  | nil => exact Nat.le_refl _
  | cons es rest ih =>
    have single :
        (if encode upper 0 es ≤ limit then 1 else 0) ≤
        (if encode lower 0 es ≤ limit then 1 else 0) := by
      by_cases hu : encode upper 0 es ≤ limit
      · have hl := encoded_word_stays_below h es 0 limit hu
        simp [hu, hl]
      · simp [hu]
    exact Nat.add_le_add single ih

theorem add_exceptional_survivors {smooth sparse candidates errors : Nat}
    (classified : candidates ≤ smooth + sparse) (bounded : smooth ≤ errors) :
    candidates ≤ errors + sparse :=
  Nat.le_trans classified (Nat.add_le_add_right bounded sparse)

#print axioms encode_monotone
#print axioms encoded_word_stays_below
#print axioms rank_compression_count
#print axioms add_exceptional_survivors

end W388SmoothAlphabet
