import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
# Four forbidden-progression certificates on the extended interval

The four obligations partition the first red site among the even cells 56
through 82, with one further profile when all these cells are blue. Cases of
comparable verified tree size are grouped. Each obligation produces a complete
red triple or blue progression of length fifteen on 218 cells. The endpoint
argument adapts @minimumnz's registered first-red proof. The immediate P110
parent reduction is by @gw2dzs2c2b-oss.
https://github.com/lefttosolve2/open-math-agents/blob/eb5087d11701505e9f505648947bec3ac412dfe2/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean
-/

namespace OMA.W315P110Partition

def H1 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = false ∧ c 58 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = false)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = true)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 r hr108 hrp hmid h3ap h15ap h97 h103
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
  have hn : ¬ (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b) := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3ap ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15ap ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  have e108 : c 108 = true := hr108
  have e110 : c 110 = true := hrp
  have e97 : c 97 = false := h97
  have e103 : c 103 = false := h103
  have e109 : c 109 = false := hmid (109 : Fin 217) (by decide) (by decide)
  have e217 : c 217 = false := rfl
  apply hn
  cases x56 : c 56 with
  | true => exact h1 c e108 e110 e97 e103 e109 e217 (Or.inl x56)
  | false =>
    cases x58 : c 58 with
    | true => exact h2 c e108 e110 e97 e103 e109 e217 (Or.inl ⟨x56, x58⟩)
    | false =>
      cases x60 : c 60 with
      | true => exact h1 c e108 e110 e97 e103 e109 e217 (Or.inr ⟨x56, x58, x60⟩)
      | false =>
        cases x62 : c 62 with
        | true => exact h2 c e108 e110 e97 e103 e109 e217 (Or.inr ⟨x56, x58, x60, x62⟩)
        | false =>
          cases x64 : c 64 with
          | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inl ⟨x56, x58, x60, x62, x64⟩)
          | false =>
            cases x66 : c 66 with
            | true => exact h4 c e108 e110 e97 e103 e109 e217 (Or.inl ⟨x56, x58, x60, x62, x64, x66⟩)
            | false =>
              cases x68 : c 68 with
              | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68⟩))
              | false =>
                cases x70 : c 70 with
                | true => exact h4 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70⟩))
                | false =>
                  cases x72 : c 72 with
                  | true => exact h4 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72⟩)))
                  | false =>
                    cases x74 : c 74 with
                    | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74⟩)))
                    | false =>
                      cases x76 : c 76 with
                      | true => exact h4 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76⟩)))
                      | false =>
                        cases x78 : c 78 with
                        | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78⟩))))
                        | false =>
                          cases x80 : c 80 with
                          | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80⟩)))))
                          | false =>
                            cases x82 : c 82 with
                            | true => exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80, x82⟩))))))
                            | false =>
                              exact h3 c e108 e110 e97 e103 e109 e217 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80, x82⟩))))))

end OMA.W315P110Partition

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private def clipped (s : Nat × Nat) : Nat × Nat :=
  (Nat.land s.1 (low 218), Nat.land s.2 (low 218))

private def scalarClash (s : Nat × Nat) : Bool :=
  (diffuse 8 (Nat.land (Nat.land s.1 s.2) (low 218))).testBit 0

private theorem scalarClash_sound {s : Nat × Nat} (h : scalarClash s = true) :
    ClosedState 218 s := by
  intro c _ fr fb
  change Bit (diffuse 8 (Nat.land (Nat.land s.1 s.2) (low 218))) 0 at h
  obtain ⟨x, _, hbit⟩ := (diffuse_bit 8 _ 0).mp h
  rw [Nat.zero_add] at hbit
  obtain ⟨hb, hx⟩ := bit_and.mp hbit
  obtain ⟨hr, hl⟩ := bit_and.mp hb
  have hxN := bit_low.mp hx
  have ht := fr x hxN (by simpa only [AtBit, Nat.mul_zero, Nat.zero_add] using hr)
  have hf := fb x hxN (by simpa only [AtBit, Nat.mul_zero, Nat.zero_add] using hl)
  rw [ht] at hf
  exact Bool.noConfusion hf

private theorem clipped_ok {c : Nat → Bool} {s : Nat × Nat}
    (fr : Fact 218 c true 0 s.1) (fb : Fact 218 c false 0 s.2) :
    StateOk 218 0 0 c (clipped s) := by
  have hM : tiles 0 (low 218) < 2 ^ (512 * 2 ^ 0) :=
    tiles_bound 0 (low_lt_512 (N := 218) (by decide))
  exact ⟨fact_and_left fr, fact_and_left fb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def redSites : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, m =>
    if m = 0 then []
    else
      let rest := m &&& (m-1)
      (m-rest).log2 :: redSites k rest

private def pointBit (x : Nat) : Nat := Nat.shiftLeft (low 1) x

private theorem pointBit_at {z x : Nat} : Bit (pointBit x) z ↔ z = x := by
  rw [pointBit, bit_up, bit_low]
  omega

private def scatterBits (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor (pointBit (f x)) (scatterBits f xs)

private theorem scatterBits_at (f : Nat → Nat) (xs : List Nat) {i : Nat}
    (hi : Bit (scatterBits f xs) i) : ∃ x ∈ xs, i = f x := by
  induction xs with
  | nil => simp [scatterBits, Bit] at hi
  | cons x xs ih =>
    rcases bit_or.mp hi with h | h
    · exact ⟨x, by simp, pointBit_at.mp h⟩
    · obtain ⟨y, hy, he⟩ := ih h
      exact ⟨y, by simp [hy], he⟩

private def omitPoint (x m : Nat) : Nat :=
  Nat.lor (Nat.land m (low x)) (Nat.shiftLeft (Nat.shiftRight m (x+1)) (x+1))

private theorem omitPoint_at {x m z : Nat} (h : Bit (omitPoint x m) z) :
    Bit m z ∧ z ≠ x := by
  rcases bit_or.mp h with h | h
  · obtain ⟨hb, hl⟩ := bit_and.mp h
    have hlt := bit_low.mp hl
    exact ⟨hb, by omega⟩
  · obtain ⟨hz, hb⟩ := bit_up.mp h
    have ht := bit_down.mp hb
    rw [Nat.sub_add_cancel hz] at ht
    exact ⟨ht, by omega⟩

private theorem noRedMidpoint {c : Nat → Bool} (hn : ¬ Goal 218 c)
    (a b d : Nat) (ha : a < 218) (hd : d < 218) (hne : a ≠ d)
    (hm : a + d = 2*b) (ca : c a = true) (cb : c b = true) (cd : c d = true) : False := by
  have inc (x y z : Nat) (hxy : x < y) (hz : z < 218) (h : x+z=2*y)
      (cx : c x = true) (cy : c y = true) (cz : c z = true) : False := by
    have hy : x + (y-x) = y := by omega
    have he : x + 2*(y-x) = z := by omega
    apply hn
    refine ⟨true, x, y-x, by omega, ?_, ?_⟩
    · change x + 2*(y-x) < 218
      omega
    · intro t ht
      change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h0 | h1 | h2
      · simpa [h0] using cx
      · simpa [h1, hy] using cy
      · simpa [h2, he] using cz
  by_cases hlt : a < d
  · exact inc a b d (by omega) hd hm ca cb cd
  · exact inc d b a (by omega) ha (by omega) cd cb ca

private def redImage (x rev dil even odd : Nat) : Nat :=
  let reflect := if 2*x < 217 then Nat.shiftRight rev (217-2*x) else Nat.shiftLeft rev (2*x-217)
  let mid := if x%2 = 0 then Nat.shiftLeft even (x/2) else Nat.shiftLeft odd (x/2+1)
  omitPoint x (Nat.lor reflect (Nat.lor (Nat.shiftRight dil x) mid))

private def blueFromReds (xs : List Nat) (b : Nat) : Nat :=
  let rev := scatterBits (fun y => 217-y) xs
  let dil := scatterBits (fun y => 2*y) xs
  let even := scatterBits (fun y => y/2) (xs.filter fun y => y%2 == 0)
  let odd := scatterBits (fun y => y/2) (xs.filter fun y => y%2 == 1)
  xs.foldl (fun acc x => Nat.lor acc (redImage x rev dil even odd)) b

private theorem blueFromReds_ok {c : Nat → Bool} (hn : ¬ Goal 218 c) (xs : List Nat)
    (hxs : ∀ i ∈ xs, i < 218 ∧ c i = true) {b : Nat} (fb : Fact 218 c false 0 b) :
    Fact 218 c false 0 (blueFromReds xs b) := by
  let rv := scatterBits (fun y => 217-y) xs
  let dl := scatterBits (fun y => 2*y) xs
  let ev := scatterBits (fun y => y/2) (xs.filter fun y => y%2 == 0)
  let od := scatterBits (fun y => y/2) (xs.filter fun y => y%2 == 1)
  have image (x : Nat) (hx : x ∈ xs) : Fact 218 c false 0 (redImage x rv dl ev od) := by
    intro z hz h
    have hbit : Bit (redImage x rv dl ev od) z := by
      simpa only [AtBit, Nat.mul_zero, Nat.zero_add] using h
    obtain ⟨hi, hne⟩ := omitPoint_at hbit
    change Bit (Nat.lor (if 2*x < 217 then Nat.shiftRight rv (217-2*x) else Nat.shiftLeft rv (2*x-217))
      (Nat.lor (Nat.shiftRight dl x) (if x%2 = 0 then Nat.shiftLeft ev (x/2) else Nat.shiftLeft od (x/2+1)))) z at hi
    obtain ⟨hxN, cx⟩ := hxs x hx
    cases cz : c z with
    | false => rfl
    | true =>
      exfalso
      rcases bit_or.mp hi with left | other
      · by_cases how : 2*x < 217
        · rw [if_pos how] at left
          obtain ⟨y, hy, he⟩ := scatterBits_at (fun y => 217-y) xs (bit_down.mp left)
          obtain ⟨hyN, cy⟩ := hxs y hy
          exact noRedMidpoint hn z x y hz hyN (by omega) (by omega) cz cx cy
        · rw [if_neg how] at left
          obtain ⟨hlo, hr⟩ := bit_up.mp left
          obtain ⟨y, hy, he⟩ := scatterBits_at (fun y => 217-y) xs hr
          obtain ⟨hyN, cy⟩ := hxs y hy
          exact noRedMidpoint hn z x y hz hyN (by omega) (by omega) cz cx cy
      · rcases bit_or.mp other with right | mid
        · obtain ⟨y, hy, he⟩ := scatterBits_at (fun y => 2*y) xs (bit_down.mp right)
          obtain ⟨hyN, cy⟩ := hxs y hy
          exact noRedMidpoint hn x y z hxN hz (by omega) (by omega) cx cy cz
        · by_cases hpar : x%2 = 0
          · rw [if_pos hpar] at mid
            obtain ⟨hlo, hb⟩ := bit_up.mp mid
            obtain ⟨y, hy, he⟩ := scatterBits_at (fun y => y/2) (xs.filter fun y => y%2 == 0) hb
            obtain ⟨ym, yh⟩ := List.mem_filter.mp hy
            have parity : y%2=0 := by simpa using yh
            obtain ⟨hyN, cy⟩ := hxs y ym
            exact noRedMidpoint hn x z y hxN hyN (by omega) (by omega) cx cz cy
          · rw [if_neg hpar] at mid
            obtain ⟨hlo, hb⟩ := bit_up.mp mid
            obtain ⟨y, hy, he⟩ := scatterBits_at (fun y => y/2) (xs.filter fun y => y%2 == 1) hb
            obtain ⟨ym, yh⟩ := List.mem_filter.mp hy
            have parity : y%2=1 := by simpa using yh
            obtain ⟨hyN, cy⟩ := hxs y ym
            exact noRedMidpoint hn x z y hxN hyN (by omega) (by omega) cx cz cy
  have fold (remaining : List Nat) (hsub : ∀ i ∈ remaining, i ∈ xs) (acc : Nat)
      (fa : Fact 218 c false 0 acc) :
      Fact 218 c false 0 (remaining.foldl (fun t x => Nat.lor t (redImage x rv dl ev od)) acc) := by
    induction remaining generalizing acc with
    | nil => exact fa
    | cons x tail ih =>
      exact ih (fun i hi => hsub i (by simp [hi])) _ (fact_or fa (image x (hsub x (by simp))))
  exact fold xs (fun _ h => h) b fb

private def redCoordinates (r : Nat) : List Nat :=
  (redSites 218 r).filter fun x => decide (x < 218) && r.testBit x

private def sparseStep (s : Nat × Nat) : Nat × Nat :=
  let m := low 218
  let b := Nat.land (blueFromReds (redCoordinates s.1) s.2) m
  let r := Nat.land (gatherAcc (fun d => force15 m d b) 15 s.1) m
  (r,b)

private theorem sparseStep_ok {c : Nat → Bool} (hn : ¬ Goal 218 c)
    {s : Nat × Nat} (hs : StateOk 218 0 0 c s) : StateOk 218 0 0 c (sparseStep s) := by
  obtain ⟨fr,fb,_,_,_,_⟩ := hs
  let m := low 218
  let b := Nat.land (blueFromReds (redCoordinates s.1) s.2) m
  have color (x : Nat) (hx : x ∈ redCoordinates s.1) : x < 218 ∧ c x = true := by
    obtain ⟨_, h⟩ := List.mem_filter.mp hx
    obtain ⟨hlt, hb⟩ := Bool.and_eq_true_iff.mp h
    have hxN : x < 218 := of_decide_eq_true hlt
    exact ⟨hxN, fr x hxN (by simpa only [AtBit, Nat.mul_zero, Nat.zero_add] using hb)⟩
  have fb' : Fact 218 c false 0 b := fact_and_left (blueFromReds_ok hn _ color fb)
  have hmb : Masked 218 0 b := masked_and_M (by decide)
  have fr' : Fact 218 c true 0 (Nat.land (gatherAcc (fun d => force15 m d b) 15 s.1) m) :=
    fact_and_left <| gatherAcc_fact 15 s.1
      (fun d h1 h2 => force15_sound (g := 0) (by decide) (by decide) hn h1 h2 hmb fb') fr
  have hMlt : m < 2 ^ (512 * 2 ^ 0) := low_lt_512 (by decide)
  exact ⟨fr', fb', masked_and_M (by decide), hmb, land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private def cutRounds : Nat → (Nat × Nat) → Nat × Nat
  | 0, s => s
  | n + 1, s =>
    if scalarClash s then s
    else
      let t := sparseStep s
      if t.1 = s.1 then t else cutRounds n t

private theorem cutRounds_ok {c : Nat → Bool} (hn : ¬ Goal 218 c) :
    ∀ (n : Nat) (s : Nat × Nat), StateOk 218 0 0 c s →
      StateOk 218 0 0 c (cutRounds n s)
  | 0, _, hs => hs
  | n + 1, s, hs => by
    simp only [cutRounds]
    split
    · exact hs
    · split
      · exact sparseStep_ok hn hs
      · exact cutRounds_ok hn n _ (sparseStep_ok hn hs)

private theorem liftCut {n : Nat} {s : Nat × Nat}
    (h : ClosedState 218 (cutRounds n (clipped s))) : ClosedState 218 s := by
  intro c hn fr fb
  have hs := cutRounds_ok hn n (clipped s) (clipped_ok fr fb)
  exact h c hn hs.1 hs.2.1

private def scalar : Nat → (Nat × Nat) → Bool
  | 0, s => scalarClash (cutRounds 7 (clipped s))
  | k + 1, s =>
    let t := cutRounds (if k = 5 then 4 else 2) (clipped s)
    if scalarClash t then true
    else
      let p := (pickMask 0 (low 218) t).log2
      let bit := Nat.shiftLeft 1 p
      scalar k (Nat.lor t.1 bit, t.2) && scalar k (t.1, Nat.lor t.2 bit)

private theorem scalar_sound : ∀ (k : Nat) (s : Nat × Nat),
    scalar k s = true → ClosedState 218 s
  | 0, _, h => liftCut (n := 7) (scalarClash_sound h)
  | k + 1, s, h => by
    let t := cutRounds (if k = 5 then 4 else 2) (clipped s)
    let p := (pickMask 0 (low 218) t).log2
    let bit := Nat.shiftLeft 1 p
    apply liftCut (n := if k = 5 then 4 else 2)
    change ClosedState 218 t
    by_cases hc : scalarClash t = true
    · exact scalarClash_sound hc
    · change (if scalarClash t = true then true else
        scalar k (Nat.lor t.1 bit, t.2) && scalar k (t.1, Nat.lor t.2 bit)) = true at h
      rw [if_neg hc] at h
      have pair := Bool.and_eq_true_iff.mp h
      exact br p (scalar_sound k _ pair.1) (scalar_sound k _ pair.2)


private def spreadStages (gap : Nat) : List (Nat × Nat) :=
  [128,64,32,16,8,4,2,1].map fun k =>
    ((gap-1)*k, ((1 <<< k)-1) * (((1 <<< (gap*256))-1) / ((1 <<< (gap*k))-1)))

private def spreadBoard (st : List (Nat × Nat)) (x : Nat) : Nat :=
  st.foldl (fun a p => (a ||| (a <<< p.1)) &&& p.2) x

private def compactBoard (st : List (Nat × Nat)) (x : Nat) : Nat :=
  (st.reverse.foldl (fun a p => (a &&& p.2) ||| ((a &&& p.2) >>> p.1)) x) &&& low 218

private def reverseBoard (x : Nat) : Nat :=
  ([1,2,4,8,16,32,64,128].foldl (fun a k =>
    let m := ((1 <<< 256)-1) / ((1 <<< k)+1)
    ((a >>> k) &&& m) ||| ((a &&& m) <<< k)) x) >>> 38

private def fieldMarks : Nat := ((1 <<< (24*218))-1) / ((1 <<< 24)-1)

private def blueWindows : List (Nat × Nat × Nat) :=
  (List.range 15).map fun i =>
    let d := i+1
    let g := ((1 <<< (24*15*d))-1) / ((1 <<< (24*d))-1)
    (g, 24*14*d, fieldMarks &&& ((1 <<< (24*(218-14*d)))-1))

private def blueField (r b : Nat) (total : Nat) (win : Nat × Nat × Nat) : Nat :=
  let g := win.1
  let n := win.2.1
  let rc := (r*g) >>> n
  let bc := (b*g) >>> n
  let dead := (rc ||| (rc >>> 1) ||| (rc >>> 2) ||| (rc >>> 3)) &&& fieldMarks
  let alive := win.2.2 &&& (fieldMarks ^^^ dead)
  let h0 := bc &&& fieldMarks
  let h1 := (bc >>> 1) &&& fieldMarks
  let h2 := (bc >>> 2) &&& fieldMarks
  let h3 := (bc >>> 3) &&& fieldMarks
  let l0 := fieldMarks ^^^ h0
  let l1 := fieldMarks ^^^ h1
  let l2 := fieldMarks ^^^ h2
  let lo := alive &&& h0 &&& h1 &&& h2 &&& (fieldMarks ^^^ h3)
  let hi := alive &&& h3
  let z0 := hi &&& l2 &&& l1
  let z1 := hi &&& l2 &&& h1
  let z2 := hi &&& h2 &&& l1
  let z3 := hi &&& h2 &&& h1
  let weights := lo ||| ((z0 &&& l0) <<< 2) ||| ((z0 &&& h0) <<< 4) |||
    ((z1 &&& l0) <<< 6) ||| ((z1 &&& h0) <<< 8) ||| ((z2 &&& l0) <<< 10) |||
    ((z2 &&& h0) <<< 12) ||| ((z3 &&& l0) <<< 14) ||| ((z3 &&& h0) <<< 16)
  total + weights*g

private def redField (even odd rev twice : Nat) (total x : Nat) : Nat :=
  let mid := if x%2 = 1 then odd <<< (24*(x/2+1)) else even <<< (24*(x/2))
  let right := if 2*x < 217 then rev >>> (24*(217-2*x)) else rev <<< (24*(2*x-217))
  total + mid + right + (twice >>> (24*x))

private def scorePoint (s : Nat × Nat) : Nat :=
  let r := s.1
  let b := s.2
  let u := (low 218) ^^^ (r ||| b)
  let st2 := spreadStages 2
  let st24 := spreadStages 24
  let even := spreadBoard st24 (compactBoard st2 u)
  let odd := spreadBoard st24 (compactBoard st2 (u >>> 1))
  let rev := spreadBoard st24 (reverseBoard u)
  let twice := spreadBoard (spreadStages 48) u
  let rs := (redSites 218 r).foldl (redField even odd rev twice) 0
  let bs := blueWindows.foldl (blueField (spreadBoard st24 r) (spreadBoard st24 b)) 0
  let mask := (1 <<< 24)-1
  let choose (pair : Nat × Nat) (x : Nat) :=
    if u.testBit x then
      let a := 4 + ((rs >>> (24*x)) &&& mask)
      let v := a*a*(10+((bs >>> (24*x)) &&& mask))
      if pair.2 < v then (x,v) else pair
    else pair
  ((List.range 218).foldl choose (0,0)).1

private def tapeDigit (c : Char) : Nat :=
  let n := c.toNat
  if 97 ≤ n then n-71
  else if 65 ≤ n then n-65
  else if 48 ≤ n then n+4
  else if n = 43 then 62 else 63

private def shapeCode (s : String) : Nat :=
  s.toList.foldl (fun n c => (n <<< 6) + tapeDigit c) 0

private def inferredTree : Nat → Nat → (Nat × Nat) → Bool × Nat
  | 0, code, _ => (false, code)
  | k+1, code, s =>
    if code.testBit 0 then
      let p := scorePoint (cutRounds 218 (clipped s))
      let bit := 1 <<< p
      let a := inferredTree k (code >>> 1) (s.1 ||| bit, s.2)
      let b := inferredTree k a.2 (s.1, s.2 ||| bit)
      (a.1 && b.1, b.2)
    else (scalar 6 s, code >>> 1)

private theorem inferredTree_sound : ∀ (k code : Nat) (s : Nat × Nat),
    (inferredTree k code s).1 = true → ClosedState 218 s
  | 0, _, _, h => by simp [inferredTree] at h
  | k+1, code, s, h => by
    by_cases ht : code.testBit 0 = true
    · simp only [inferredTree, if_pos ht] at h
      have pair := Bool.and_eq_true_iff.mp h
      exact br _ (inferredTree_sound k _ _ pair.1) (inferredTree_sound k _ _ pair.2)
    · simp only [inferredTree, if_neg ht] at h
      exact scalar_sound 6 s h

private abbrev C := ClosedState 218

private theorem ck (k : Nat) (code : String) {s : Nat × Nat}
    (h : (inferredTree k (shapeCode code) s).1 = true := by decide +kernel) :
    ClosedState 218 s := inferredTree_sound k _ s h

namespace P1
def red0 : Nat := 0x5000000000000100000000000000

private theorem redFacts0 : ∀ x : Fin 218, Bit red0 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 56 := by
  dsimp only [Bit]
  decide +kernel

def blue0 : Nat := 0x2000000000000000000000000002082000000000000000000000000

private theorem blueFacts0 : ∀ x : Fin 218, Bit blue0 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_0 : C (0x5000400010004100000000000000,0x2000000000000000000000000002082000000000000000000000000) :=
  ck 17 "DmNlmGcp5HUfJY5XKLmYnZRcNtjMfC5YmyqblSMp3EuM0bcPkY84sNsY/JCvijPjhqyYs3GmHG8ZNh5Rclk8+KccZjxmTPimdSrxizYdjSbGPKxmNieZUuLZJyseMz5TLJPJjeKXJ8ji5hzLjMyYbYz4ylzFTybGHoW40WdymM4Z2ZN4sxrP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_1 : C (0x5000401000004100000000000000,0x2000000000000000000000000002082000010000000000000000000) :=
  ck 18 "BNLGaNmStMldpHwzZHjKcjzLG5SysjlyjuSnGbF0acPGLk8jLpM/E5OZK40xslm5SWO5HKOVlZWXFnyqJuHF5TKyY2yuHMVOXGbkzJslZmM8Za4oeXHyqR5TkbYmzjM5TMnDfDpHKzMjOlmXlHFljY1jK2NcpcqjPlMscqbKOH4cpxWZZFy48pmNlx5Kyaw2nGxZHLY3JmVi8af"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_2 : C (0x5000440020004100000000000000,0x2000000000000000000000000002082001010000000000000000000) :=
  ck 18 "DMxsnQtotwdONcaYp2VMnY1E7ZR0yfE5MmPhsmMvOUw7FzlUcyY3yaLibNjYzMaTniLx4rLHJuLMZlyk4a/KOVMmpZuDk8Vy5UbjOHTTSyWMyxuLMuVSvJmlUqssV8Y+JxYs4zPKNsqjxjJs+TGOkfGsaXlMbKXFmS3E8af"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_3 : C (0x5000400020004100000000000000,0x2000000000000000000000000002082041010000000000000000000) :=
  ck 19 "csjDyq4XHcjlZVmUWtxymNjOMm5GPKWPMNh5ZHeGtB54cl8Ms5MZWeVGpOU5sfGoq1B8mZXlK1LNlQ3I7KpmZnGOjOLWU8OLo08phzjPjMjbKWNOcmZqHJm8mOY0blMnjUcyfDmU/IsY3Gjjw7lTJWGc8pnGPxM5jG5ShzNxlZlsSnjTKniys+UcrEN7OQ8jMW4fGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_4 : C (0x5000400004004100000000000000,0x2000000000000000000000000002082001030000000000000000000) :=
  ck 19 "q0w40rjrKqSrxqTjY5FsqLdJPjSTykeTPOMymhVbK8jLmcah5Rz8pY6ZlHKmcOTbI7icWht5GmON8lli5TMblDtGh4+HLRvJOYzOHKNmNysZOk5cppWeNMzGjY8MtsZO4jxjYtZTxOU5xpjWeLRmyxsjjXKWVlOyS5ZLjT4xcrFnGjxajOVxSzjS4zM5LR+Ucpic4Oy8maM5SdlZVkpfDZOTKy5TKfJMs5MuTUrkzxf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_5 : C (0x5000400200004100000000000000,0x2000000000000000000000000002082001034000000000000000000) :=
  ck 23 "CXI08bE5krXI2U04ZVsdlLMeNS4zRpxrjDifjRTYzM8G4eG3h0pVxNlsM5jH8mRzidOMyqymZZxZx8VjWVis2NTGcOXZLKxmwWvOUWdE58ZZU2LMuGZynhxxOXKjXlSXJrIzmYO8qrjNKsjmjZxR5XDmKzyWOTvDOTh4pxzo0apYtYZ4x8HqxG4+MjPRmjLh3GXKeRnKxwbk5PFjcuDsnOHDOWNxo4z8minjMpTp5ZVKrJyG8PkjHdKxaUc8Yrmlyw2VWyh1LO4xmMzyOU4sbk8aY0P4yscqbJf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_6 : C (0x5000400000004100000000000000,0x2000000000000000000000000002082001234000000000000000000) :=
  ck 20 "Bsh4sZnlyNKY23JGXllM4c4zFzLxojOzkeJs5GlxZPKpS6N5KUvjRjkzxllTkzhths8qlmLSeFzLMo/ylTNY5LHhi8mPhyjjThtGOZdypclZylTk64xx0ZGXOHOTU3GZlSnjPknKWXBzlclZWGxxuTTkw1ssvIyynLlkc4+GOjSNjfGmWVxRsZ4Z1xli3kyNZaNS8OUV6TSxvKVlotON5SxM2ZTPKmLpU5cqU5WLZOSsm8i06HTo0zk0rMXK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_7 : C (0x5010010000004100000000000000,0x2000000000000000000000000002082400000000000000000000000) :=
  ck 18 "Hk8qcmpNyoO2KnHisacMzrCzjWNlLPiysjsVnRLh25KbSrErnxmU2WHGxWxlN5OR4cnMWY3Gqi8qj4nUxk8mXjB5mw45knxmUri08HryY0m5UrDZ4zJqOWcXKZ40ZhsvGYtxpOisbLkWcZl/IeJ6cZjFXKa5G0blGY3ONJZlxTiyWfkPQ5bKZTjY+JPRzGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_8 : C (0x5010001000004100000000000000,0x2000000000000000000000000002082410000000000000000000000) :=
  ck 18 "LMM8o1LJyZ4Tspi8mW5MmVssNmVnlLE5rMjOM5V8oxjOzjJ42U4ycqc8Wg5ZdlkrixxZPiyWVnMpaUbYzG/DLktLhx4Tw8mTY1ymeFspm4PKpi2TNLxpVRuPhrGlWcpmZNk1jMbKfJZpGm5Smcslj8jOSrK5TOcjluUnJnGlspjmRzxRzmNyjOT8mSc5jJnDjZHxjo8pbFjmLhviOjZNy4nRspZcyNjXDOZjxpyjVMvlRsqcZw28ZkssPGo7jFXRjuDxllVxyaLeQ2XKotsXFaf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_9 : C (0x5010000000004100000000000000,0x2000000000000000000000000002082411000000000000000000000) :=
  ck 20 "psdKZLOWUzxlnJXGjLjU8i5yqLODOZVyOcM7h0azPKJjXC4z5GnGUzOLxpsYPmMXxaWPGhnjM+UrFPGUm3FpS5TfKJyspxsOcqnKWjY1PKZk43E6LMvCmy5lllSnOT4xyVpcZVOOlOVRnkzyLThk8+SsWcVmckzNklzZLkvKMbjlUqnnJTjinYtxpmZWSO55GyZjxjnDbGGeSdlMtxmWDyeL8ahsazjHD5Q8mjyVmxj4NPGV5MbDw0PlNjSsmbKlVn4awfGjlLw4zWJnONymlZ4Y5xh4eQ/CuSsyk5T4qyyfJoXHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_10 : C (0x5000010000004500000000000000,0x2000000000000000000000000002092400000000000000000000000) :=
  ck 21 "xqPKGtmU4tlE5niY80rlSuUtJjyY1nKY7ylZi2M0eMrGlyblMtI3ibKcrFpuMsOlcZ8OI7ipypeNK5VLJyYxuLl4S5XSVj0UPY0fhsHOlcZS5HH4yOnLGxxmPyWZieLY5NHKXGeNRnODOj0WYtsLZZ5DPKZjyK2xYeU3DYrPw44cysmOR9hY5yXDp5JjxpsZY3jK1FclLWMvKNnKVTxnyMzGyWTjyWZbjLSmaPibGbGqf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_11 : C (0x5000010004004100000000000000,0x2000000000000000000000000002092400000000400000000000000) :=
  ck 18 "DScpxjRbZLyWVY0bGfGVkbJy6MpnyaSbLhq3DLllG4tw6OTG4xzlTRfJqM4sNlcTjnkbNJsjTlnKWPKYzk2U14jnDY3GOxuTcZk44bmNlJjyTh+M4m0pTllfI2WMuLZkjsmxbKMxu40qcXGWNHTlNidS+RsysTlw5yWMfirSyxtI1kbOjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_12 : C (0x5000050000004100000000000000,0x2000000000000000000000000002092400004000400000000000000) :=
  ck 18 "KxlJ3IznKjmlTkazG8OTlHnJY1splicaL0aTTjNlk3B5eTItnk0nJw4rM5xli2lfCuG5RyNjyizbiPONRlw5Y2xqSzfA8OWW4o18kmcxq5Y2LKy0nE2xWeMWXDsVljN4mVxmNv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_13 : C (0x4005000010000004100000000000000,0x2000000000000000000000000002092440004000400000000000000) :=
  ck 20 "BTDZTYrYrNHFLuMccaXZPGmjYxc4yVyeTR0px5Q/KOUsVnxlTxmVYMuxm5RhtcqY8kPhvDYn4ZxpYpvGniNnDReLcj8mNlhssbmMacTky41XJpS8NmS+NEuLZxks5PjLDOHPFpWJ2JvknFmWcYuXyKc2SuKJ8syeLQ4Z3I2MuXko8Y8bijymaOWM8NpOLYXfFjLhZxbjHKqPDo+QvKM5cZacmXjUctJox4sfisqNyOcjY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_14 : C (0x400005000010000004100000400000000,0x2000000000000000000000004002092440004000400000000000000) :=
  ck 15 "MxxmakzknxVljMlvJlOMtknM4XE54ymw+MPxaMslY8nFujRsNY8W8mNSmZynjGOOXMuMacqXKZ5TDsqfA+VirK5MOcZpZ4f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_15 : C (0x400005000010000004100000000000000,0x2000000000000000000000004002092440004000400000400000000) :=
  ck 20 "bDlbJpkmXY2UcaaeMW2LSxvJjWOlHjTKzktFsZrF8jjivKpjNjjGV2FjxnyTDuHY5J5Sm5JjXGnkdLHkUuw/JM5i1jFzKllyqZjxsmU4xt4cNZU1w8lyWYdyNRrYvhqVzGWZLjeNDlbI5ZmcSx6ymU4d8VaTZHLYxxjzKjNmMzxWY5caoziyrjjyWWwzh5FzcTHMeU4+KXHGM9DajTS8PiyaNlylswecacG5TTmxaZNF41O4zTKNjH0OPyYcw3MVnJjFZ5VZLNGyZvDlleCT22Ix2LLwy1yqPKqZlH5RTyOcqMs8hV5is5N4yxTjHZTxUtlHLk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_16 : C (0x40000005000010000004100000000000000,0x2000000000000000000000404002092440004000400000000000000) :=
  ck 18 "GjzGYeOKXxpk2M3GUT5VxmTGuMrjNGfEc44nxYluTGeRuTGspnKmyTTlypHj4cscaXFWKzj4ZscPFjPKcZaNYd4cnE2OxOTyW4ZykyfJbBzlZM8WHlT8NKbM4bk0WcxnjLMxnDM4zkqfDSrk5XkzGpLPJmaPJZjcpakuVG2XlSZYrY8aiZPjK8ZQ65clWeRjsOOR2PJpbxjmRstjLLOTTKsqZNnKjxmlUyw+GTz5MxmU8eMdSyZnKmLLnJpHeTB5J8alcpjco4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_17 : C (0x5000010000004100000000000000,0x2000000000000000000040404002092440004000400000000000000) :=
  ck 20 "DSXFo8hzli1xZyobDbxmUzE5k43Kxmjl5KONxnHjGfDZWGuTlMy0Ut4Y9SHo7E2GzeLSPMTO5MHmcmO5MrDsbI+HKoauNPJWORcsnjPKljPKMjcxn4pysLWOTw5xNZVjNkZrLLi0bM5UrNw42w2Hw2VJnhzo1KbxWo1OHOcZHMzjM5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_18 : C (0x5000000010004100000000000000,0x2000000000000000000000000002092410000000000000000000000) :=
  ck 19 "LFLnRom0l5TM8OMWxeFNcxZo3C5kxtjGz4bJlxUzmF05Fc3w5aNKo3jUaWU5xh3lHLKZjZkYt2HivxZOFZeMLccjG8WHZPJk2MmuMTw5+UzMWg88WE+H4ymkdTw6afGKxyeD5CnxrJjLmeUnRjON5HI8jpYXWU5RJ8rxjlcaY1KeG+MlxpxTpTZMmyxrlM8jK8kpstieScov5GpVtKMzcaka4s3GQ7mG0lsfDic5Hhp5HR8G2ZUnLkdGO4zyOY5Ph1JcOUxm8mKlx7GK+TLMw6hV8h5UlvJUZbkNsq4OxbhyNnGm8VmR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_19 : C (0x10005000080000004100000000000000,0x2000000000000000000000000002092410010000000000000000000) :=
  ck 17 "GZws5HNyY5lWUps0N4ZcsabJZ4xpxxlmV8piXKOkymbxJ2VkvJXFZaLKo8+UHyVsxZj5D0scayWnyMOeVlUXJnG4zMHpTxivGcaM4y+U0WjjPFmVlmcTOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_20 : C (0x405000080000004100000000000000,0x2000000000000000000000010002092410010000000000000000000) :=
  ck 15 "CNY0vKxZlUXkkrpxvGLpOG0pyY8mPjMZWcaTZxStk+SbyaMm5MXY1ypmDtlHQXjGPOeNHDo8h7HJmONf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_21 : C (0x10000005000080000004100000000000000,0x2000000000000000000000010402092410010000000000000000000) :=
  ck 15 "QY2eyU5WKyeLcmUnlMWsOWVxsm4cZcmR4nPyi5UxWHyuUyVjHlXBeS5fKM2YzkspxlnkyycozxmLg62M54ccmsnKaTlyZWZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_22 : C (0x400005000080000004100000000000000,0x2000000000000000000010010402092410010000000000000000000) :=
  ck 16 "DUZcmWGslw7g8OXkbJlwucbFlRpc5PypHK4WcpnFo2XyZjNSVjldFmixblkc+MspmZcprKk42VrGVi8WTnyjZTLlMuVGeMeMxxh2lyOl5UPklaysleVU0aZWaUZ48mYyxll8Zg+SuMr5Ic4vKck2VlbDK8lY2NI7k40/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_23 : C (0x5000080000004100000000000000,0x2000000000000000000010410402092410010000000000000000000) :=
  ck 17 "UxzRZUc8qcqnJTk7DqZS4zjHyix0l1k41PGY2ZTMTq42TM8ZYuTG5MsXksaZTH4yyqk8ymxWaZbODjPI5M8kePwuIvHjhnId4bOI7cOVSyj4pTyjym5NI8mnjMypS5w7KNyZGjc8MeYd5SrNGNk8mVR8lYzLLxTDbOLkZxs8maZjKZzkqczlT5KjiuTyh2LPFPI/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_24 : C (0x405000000080004100000000000000,0x2000000000000000000000000002092490010000000000000000000) :=
  ck 17 "EsxyLMoznlUQ3L0T8aZHhsuSNtKh+LSbFofGfDF1lcaYbI8qcisrlTk2LXGnjDOWcOOLjjyuUa1FrJY5uK0Y9GNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_25 : C (0x5000000080004100000000000000,0x2000000000000000000000000402092490010000000000000000000) :=
  ck 18 "UXMTsOIenjWSrG8Ljhrxhzh04nG1Dp4WcTiZ8ONXjLHxjhkx8uMx0Y8acOhuuRmYzOMvGajOTcZ8qZHONOGZWK2VRnlQ2fxmY5NHJj4ymc2TVONHGcqYzlVlwdnlF5LKxmjOypo1HGNsT4p4cl8K+FhuHGXwy8o1PGmY0uTHFuHQ2xZW4VmysPGfhspmyTlZDaydh0rE6jyoz8RZeJyyu8WOVFbi0XRo8YzDuKnYfiZPGsTjRryONRl3jRpy4K8ak5DvDcqUuU0quUm/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_26 : C (0x5000000000004100000000000000,0x2000000000000000000000000002092490090000000000000000000) :=
  ck 17 "SzRyNwzmZPGNxWhnxDssecpjakPOMdQ68OOULeU04XDsZslqW8mJzpQfjXCx2KyOLTluKxljJbZj4bB5xi4tlXPIzYzD6Kxi3F6VFUT+iOyjMw+NKdlIzvg4c7GM084m0f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_27 : C (0x5000100000410100000000000000,0x2000000000000000000000000002082000000004000000000000000) :=
  ck 17 "EWVyVmjOmTR1OK1jcpWVZFmj40s4k7YqNHONwPTlPDTkdPkzxSzkuZLK2NjQ5xpyZxOZOeJxyVmL5SeRtxmSzJZyVo8hsbOKn5VHJv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_28 : C (0x5000000000410100000000000000,0x2000000000000000000000000002082100000004000000000000000) :=
  ck 19 "dMWZzKajNk4zDy8ozk8aHw7GjmTk1Iz5FuLjLDZzKYsbxseJxjy8qY0uVaNFnZI5yN2JzMpjllnFpjaTw1jM5iyPJx4cpx+TKxrRyi40q42NTykqc4y2eCnsaxeSWPTE0bk1cVK4o3xkbOPxpKxxbkZcm45UxsZyrFjLjHiXGjxi3j5MqYzGmfC2VjjzE6Pg7I+FxM8YePKg8eIbn8qY2NJnGjMzibeJxPKRuTPhybJmNlK2N8Lhh+GxcONY1l4sqqMbx5TSj3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_29 : C (0x4005000000004010100000000000000,0x2000000000000000000000000002082000000404000000000000000) :=
  ck 15 "zE8yZjYm8YastjUbwrw4zXGMZxjeMlZWMrcclmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_30 : C (0x5040000004010100000000000000,0x2000000000000000000000004002082000000404000000000000000) :=
  ck 15 "HIdk4yVxxWxsMdp4LnKxyXxo3Jkw3lKzIzllcjdh3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_31 : C (0x1000005000000004010100000000000000,0x20000000000000000000000040020c2000000404000000000000000) :=
  ck 15 "EbJY7MOm0VRXk5UatyOGl5k8WJx5NkpnOR8lWFtMbLk0k7MHTwd4spXMsnDZYy7Iys5Z2HC8U8jaM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_32 : C (0x5000000004010110000000000000,0x20000000000000000000010040020c2000000404000000000000000) :=
  ck 13 "Fp0ZkOS88YcrxSN5SnHymTZHi2Ubw45R0xZXhZxspnimcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_33 : C (0x5000000004010100040000000000,0x20000000000000000000010040020c2000000404010000000000000) :=
  ck 17 "BHCzrMxlNFtjOUZ8ORzhuUdkbGsXBuNcZeUmcpjylTHnGc5IzzC5ONykytk4xsvGNhx8pbE28jGsso64nSl5RqxpuWUWOMy5HKnk0yfIzNk3DOPEeVLeMcpyiy8WK4vJmcZUpm8SeYy4rFsd8RzLDZbMXjKZ41QsuyYzLOM540v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_34 : C (0x5000000004010100000000000000,0x20000000000000000000010040020c2000000404010040000000000) :=
  ck 19 "0sWk6Y2U5VPGZOLjWMrHGaZxrjVKmnMavJUuUrjUU7k8jjRniy7GWkeGzjRzGnGo3LhyZWHeVI08ZTpynkzJmWyjySyrknyU4rGz4WWNPHhx0xOZZORxmymTJzjnRmfKZOUx6VjTMyZ8k0odJ8rlkzZxWMpnjkuSeRbFuN8o2TkrkxlysmjN4qjaxlcrJZxo3hnGzDS5JnjOXJlnGjjLhs+MWY08WonTybOMyxsrJljS5LMZnw5kbNkzjM8ak5jjKypsZdG4yzLk0Nlxxab4snGyZlZMxryplNZM40byOjZYzJxnkzLiw3KnPFSmbmmJ0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_35 : C (0x5000000010010100000000000000,0x2000000000000000000000000002082000004404000000000000000) :=
  ck 20 "DnDijy7Ko5OUnPGMx5Udky8mZjWS4uTTLjVNK5SbJtDHHysNhvw41osch+B4+K2LHKaLLxrD4clxWcllnEbxTmdFYeUPMZ4ybMr5MbGyk4zlTllfKky5J0OuTKxs5J0asoxuHxpo2Mct5DR8rKWHjNlMZbZTMZzizF+SjKpkrexrGVmyU42SuWRk7SxbkyVcslrJa+Bz0NjS/I0OeGlsWLYs+MpH2GU8NnEzjHJvGlYnfKOMeSVONwxjvlUOMbcjOLjLeTSWLsV8WYyuWJPIZ55DlD8lMle4spSeVktjTMmPhzxlOS5GdjGPZR055DHywbxjOM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_36 : C (0x5000400020010100000000000000,0x2000000000000000000000000002082000014404000000000000000) :=
  ck 16 "ByZXGk5G9GOlVxWTYdjMbkXimM3GXyVJ42MyzI8aXGZniNspZlZVyLyONHjPjKVyjOx8o40ycuSsbJxqNlNPjRm0M5WPxo2HLlLGmXGlxly5KNzE6jGzx4zlSyxnGbKK58qOHJw+Fsxsjyo2WNyeMuKWSc8Zw1jf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_37 : C (0x5000400000010100000000000000,0x2000000000000000000000000002082000034404000000000000000) :=
  ck 19 "LGxxmGeNTI/DZMfGY2TlRslcWZsfKUqcrK4NldGY2Tci3DmpeNSsuMacjNSzmNxYxuRrOSsx8TG8YzlWNkuMzDczJT5LOJy3ypmLMUekxfGlaNw3ksWG8U4nPHkzKbJpPMLbJG8ZpZgyf4sw2DcZ/KNpTjks6VSYtlLxjkm3IxzHkauKx2Mayx+NSrHimxXDlNJvJlyLYeyUyuTkw5zKZxmSzjhrN8WmlGs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_38 : C (0x5010000000010100000000000000,0x2000000000000000000000000002082400014404000000000000000) :=
  ck 19 "LEzY2Mqc8qkzDON4ycXyjM5RcsmXhjxZspOV5MjaOVOU3JlWlyllot8qksbirR40zjxkuG5TIbnZRmcpcPhlxcOxlh5nKm4ahvGOLcjmjLZj8Y6UeTyUXFpqzlFco5j5HJYeMnhvDZMuU4srDR9lWUdHPKZjxo2LeSWI3hS/GlYbOHyWlNlk8Y240o8srJxlTkzl8NFyV5FccVjPDaTTcZZLj4tKmUmeR0izvFOMryaVkc5RsZvlMsHaRy4Z3KS5PP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_39 : C (0x5000010000010104000000000000,0x2000000000000000000000000002092400014404000000000000000) :=
  ck 19 "VTMnKjMmTzBzmyaVmTYdcjHnis5NK4ivJo7GplONcvGZOWTKmY0y5TKrleGzKXGxsaTR+JNlylyG7lDayZcjjvFMyysrKnGceMsO4dJWZT4YfJGzmcHqV8lkxbkrKLZTylYrcTaOeUptDOK2TLTylTFp7jFZWyOwecZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_40 : C (0x5000010000010500000000000000,0x2000000000000000000000000002092400014404004000000000000) :=
  ck 17 "Y8llssMecZozY4lPkbOGdkyofKo8jpWLfIqnjTlSssuRpxkqPxZmVG7GWjXkaccaOK2N8lk4zjOMcuSlXKjZM5y4ssWS2eM0sWY3xi4a2DzONGTxZlxpfItlNSyXh0qcLvGphWyqUtyPjIecbGM6WSXZKzyYmH2R8peTMZU8oz3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_41 : C (0x5000010000010100000000000000,0x2000000000000000000000000002092400014404404000000000000) :=
  ck 19 "zE5ck4tkxo+w2UOPDYr8HMsfEnKZTyWTuTLJnhZxOU8ZyZ5LPGlJcSpxuMsWXyZTjORx5LyljjOU5S5LKNjz8Y2WF2MmMvKUqZnLlw44XlKjy+UXGmcZONG4s0HnjKj8qVjOSxuRpl+TSqcslsqxmmSxyjzjUzGNuM3CeRtkzOVRtZTOLLcYzjHhS3H4xjodyORnjxqVLMsb8pMchy4s8S5Pi5VMk3Gou5RzHJsUrpPIfJjuLI7KcYsuPlUsVLZGfJZyaLKvJVY1HsaOKzjHLLkb4ZsnMmHsaYx8jUqzlHOXKTGcp4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_42 : C (0x10005000080000010100000000000000,0x2000000000000000000000000002092410014404000000000000000) :=
  ck 15 "DQzHksaHcOOS455HlSj8WKHxcl5Fw6rcpHiSzuTDnJY+MblUmlsf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_43 : C (0x10000005000080000010100000000000000,0x2000000000000000000000010002092410014404000000000000000) :=
  ck 16 "VEeGXkw1eTIrcnJ5RmVyY1yjY5XixnLGXxZmMsZjTnGOZ4zlLGM8Vo88HM5M5UONnkxZZVxmVeG0snZLLKaWcayWY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_44 : C (0x400005000080000010100000000000000,0x2000000000000000000010010002092410014404000000000000000) :=
  ck 16 "EsY8Mx4tkcmdwWeTFylmxTOMfiPI3OUZLymOUPypm8o2VY3JUxbHlSXJqO5Rsl2VclRnGPlKFvHjPCdOZhqpxuU0mZyOyVM42TZXkyyY3MleTNGxsnhmLZypmcqv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_45 : C (0x10000000005000080000010100000000000000,0x2000000000000000000010410002092410014404000000000000000) :=
  ck 17 "zGNhrG5LLwuOTJ8OWTh0rwnYtlKzyk4njVLFyfE1E5jcxyqleMxuUtMbK5JxpcmU3GlyfKNRuJytZVMnRa4PJssnFmfGi4zjLTJqHxnjLJyV4sOxm4os+TLGxZcZyyOWOU8ZlTk2cmYy2OTxqNjM40/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_46 : C (0x5000080000010100000000000000,0x2000000000000000010010410002092410014404000000000000000) :=
  ck 20 "MzGPJnGqXJZjY1U5G4dxlplSjceGN0TOeFxyqV8WlOlY0suGpzYxy5SyxxrxmUp41lMyyWxcnypNh5ZHKzOGjzD5TMW8pmOizYzNJyjaVcY2HXjTFxlsniozyPFmPypaQtzMyyZjeTGXjTLSxpcPGTitjeKnKPJY+VKlUpy4bXGNXyaTZmONGWZM8j4acyS5iviwsuxq5HJmG407FLOTON3E5UuLHYT2StLjMqsjleGnUeVMXGeUbLLKw5i+SwuWLi40ryivKNjjlLypqeMmxrGxaORyq401jLRssnymNMovks41Tw6lOPA9v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_47 : C (0x5000000002010100000000000000,0x2000000000000000000000000002092490014404000000000000000) :=
  ck 19 "BMbGylyLk4sXlTGmcTk+Jlxp4ZSt0OUvjUtDmNMy8lYtsplnGOVjOibeUs0lPLJymjUqzyqk5LOsjZuUpjmLcZZxObyMadjjKw8jZcPiVsZcmlsqcqLMXlZMadZPFLpMx5WL4yycOcxacapXDZhy2R3BzY5ZTkfDYektMzjPgeJ8sVrF4qXGbKOTY3J4XMxPxLOMqW4cpG08pkWeH5MbHQblRjvklXlJxtFo8pWyY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_48 : C (0x10005000000080010100000000000000,0x2000000000000000000000000002092490016404000000000000000) :=
  ck 13 "NIybrDSxyeZU2Uo3cknYZ7"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_49 : C (0x405000000080010100000000000000,0x2000000000000000000000010002092490016404000000000000000) :=
  ck 16 "DGUZybkcrDaM1lV8yTocmc0acuUZPjNw6iPDuG0M6NeMzLJWsNuw05RuM2MxjY+S0Zxo8Wkx2Nk8Y14cZzhqS5HyxjOJz8WTHjjMZ5Jxp4w840sy3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_50 : C (0x5000000080010100000000000000,0x2000000000000000000000010402092490016404000000000000000) :=
  ck 22 "BGysY8lmXLI44zlVnJTlh5xo5NyNaRieF+DyrhnF5TSjmw8mUtvKTkZyuHI+WRswy5GzxpZLsmM2PkbE20VmMeM3EsabizyN4nKcOLPC2Y8HjjQ2cblSbKY4z+NLMrlGotaxjmSy4bI5fxjmNhsbjMceVGZa5UmOOKs2K3GYuXKLcpbDOTnJWsiY+Mx5l4ch3INlew5NJnyTjZMmyc5SnHJl8lLp4dKcZaGc8Zos8Yo3mXjKw5hvE6VcjyNLkszlUnGXlMcls/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_51 : C (0x10005000000000010100000000000000,0x2000000000000000000000000002092490096404000000000000000) :=
  ck 13 "LGMblTcqyxqUbg7ixvDjSdJ4yZzlJ8SHjjyug7Gf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_52 : C (0x405000000000010100000000000000,0x2000000000000000000000010002092490096404000000000000000) :=
  ck 15 "COyxsacaHjYzLlHSsmjeLMrlTJcZ2U0nKPGY/GLjhzPJTJuLVjTjPKVDxseStKcM8inY3kkuPFpeP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_53 : C (0x400005000000000010100000000000000,0x2000000000000000000000010402092490096404000000000000000) :=
  ck 14 "DMG5yyU6M5GysrkcY8XjXI2YtlKylzkpXKbYpXKy8Zh6VOTGysbxYxsp5TlGXGnLlLMybGo0+MZnKY3P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_54 : C (0x5000000000010100000000000000,0x2000000000000000000000410402092490096404000000000000000) :=
  ck 18 "VSymVOcOLZNcqlxjmOcmaKy40azlKmacmNpcl8maVHmQ80m5LMyacnJa8lpRdMGfORWY4vDo8jxpWVTHO4c5GsssdFWfKNZY2KnLjMsy5UnGjOWXGWXjNMZZTjPGY3jTKlsZsuUxdJpTmMcvJWNOyoeFbR5PFhs5mTL5GXSqrErOZHKxrxmYZcblchuhePkbLJ0o5mTMvPKOWTOTjUO4seMnKo3K5QeyVk2PIuY2xWlmXDcorkjZw45eMvjTI8bKmaLPJlsVmTynJaWH5KssqsZHyWOR2VibMOMfinMbv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_55 : C (0x5000500000040100000000000000,0x2000000000000000000000000002082000000014000000000000000) :=
  ck 17 "BxaWJxy8OS4cLkeXyRuHHSeHkM8lM8PjMObE8lHjDflSmbFY+LQ48WY2F3HyZWLOJycbhsso7KTnFuNGRuw8k1nkqspm8oulOUxaeLJ4cp0yqONjRzxmjWSvlDyVlkcpvKY1mTMbLmN5RsSZV2OyY1mcZHo+TGSzlyY0uclTORynwdo/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_56 : C (0x5000400001040100000000000000,0x2000000000000000000000000002082100000014000000000000000) :=
  ck 20 "LDyVcqVpTw2VRzxsYlbqI7M4yWxZbxUrjOTLOUxsXPKmWSrLjGyuUtRp5MnGmxnklnLKZyk2OeNSXHJlM8ZYs3jMrGbGmOHyZNl4ypWLJZ48OZxleTDbDOU7DHnKWZT5LFZVWTKlnKnxNmg7M7GHZ8pHSdhuQ5PKOj5SpnFmxitlPykzk4c2NFxnhxbGVmbiOMvKOcnjGVjY8pZYs5cqYxsrmxpxmFsbOHeMZbKZya5DZjyk6ypxOWRzlNkrxqNyNOOTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_57 : C (0x5000400000040110000000000000,0x2000000000000000000000000002082100001014000000000000000) :=
  ck 18 "RxTY2Vxi5UdPKaNxObDMycxuNYazOUsyjsp4OVTcpVZfKMZx2ixZnG4bFSzxotvFllUTpxuKTY6PiPGmXFmOM/FjjhyXMw2G5Lic+UqY4XRmvEznFkdhtuLMaTGx8aYsnypTOHxmRy2H5J0zKNnJLjWVZmUOzlXGpOVZMbOXDmOTMvDh+K1GV0mZZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_58 : C (0x5800400000040100000100000000,0x2000000000000000000000000002082100001014010000000000000) :=
  ck 14 "Eo3MkZjzjRxbGXkOTcZk1yHbxWWU2VFZHzlItnFcVL8aUjxlzkyspZXhyspxpnBbnlUlPGsmfDixo52Q5PDuLDK41nGVY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_59 : C (0x5000400000040100000100000000,0x2000000000000000000000000002882100001014010000000000000) :=
  ck 18 "FHG0cmaTK3FDyU5T6VJnko8OY+KxxrLhxpljPK8TlLlRlypUvKjy4aNOeHSmYbOPDxrkxlOykc5jXKZFc8ZmMcrk/KZjOScs4dG4mccNm5KdHKXKnGk3hxcnG4xnDyxWlcphnGnjSyw+HG8ZWRWnLlOSyd5UF5xsmY2yRsayeNGXxTmD4xsuMsZNjyx8lU41XjRawsdmNNLxUrovKM5PFljeTSycOM1KeTK8HM5GxpPJayYvkyx3JWHD8pUZzjjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_60 : C (0x5000400000040100040000000000,0x2000000000000000000000000002082100001014010000100000000) :=
  ck 18 "GjczGS2PGUrFTGuU8pj5OQ6w5Z4mOYdk3GYuG8pw45fJpZVNZUbLjLMZZPMbksp4mOycyTmWTjY0bcmsqbiNspNjYczcaM2M8ZmNMrknlU3JeUmmR0qxnymOVTyjZTPxYZyY5OV5JTl5VI2Uvkak8VjOMzk7MmTZ8oeTlKNjeUsZcVUs5LHWTcaHYzjcOjUqdjN4tCfI2ZhzJuPJlYbG6XjLRZv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_61 : C (0x5000400000040100000000000000,0x2000000000000000000000000002082100001014010040100000000) :=
  ck 19 "FGo8o5jG2TlwbLjJuM8oVw2VLSn5TMaXKVjPyThtimrHI7ylTGpeOUzDPLyTh2FnSaV4yPKV4xyZjdGTcZkznGXFllLkz4dGsUmPNlOTSuNMsvB48o43xZNWLGmeTHRsllcZM+GtKZyxmh0nlK5cahc5My+JjsrJaWTlLyaWlMHZeNidPKQusnGN4zi2MyxxpnxjaUyZfhlxshnjOTHhsZnLK8OpjJnkxSuVeFnMxjTk+RzGZGzjw68isrks2KdKjeMslzZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_62 : C (0x5010001000040100000000000000,0x2000000000000000000000000002082400000014000000000000000) :=
  ck 18 "EzFPDw1Jwsc8ZpRvGmONjPjQ3FlxnyLg7FbhbTjTw1hOVOcmXhsqK9lMmYs8pY5eTKVkx4bLKXY0TvFmfBnh5LGN5FlJ5MZyxvKVsSvyjVjJzi1KXFuGTOTypWTZcmXiyY2XGcozlH8OR4xjkbyjZTjWeFl0cljozlR8qY0zis5NM8ONyaaVeMxXC8VMm43KjsmjHKcm/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_63 : C (0x5010000004040100000000000000,0x2000000000000000000000000002082401000014000000000000000) :=
  ck 18 "VHHGY45KsaV4L8OHk7E6RVyxvJOHNlMZOyY2R+UzI8mjXGRxPjKzlR+HHE3kxpMzypnxmOkbJbKcmmTOM5MvKZk1M5fKHhzMONkqfDWl4xyNmcjZOKmy+RjxyvGpVZUmivGaR8eTGybGOU5LPJh5mOM5Lk4fGi2WFWyuRs8mT4yyaYsY55Q9Hw4xeTylNi/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_64 : C (0x5010000000040140000000000000,0x2000000000000000000000000002082401004014000000000000000) :=
  ck 14 "BSZo3KWNwzjLPKUbkanKeLEt8jkZW5yUbHpTwPjMspTPBbjZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_65 : C (0x45010000000040100000000000000,0x2000000000000000000000000002082401004014040000000000000) :=
  ck 11 "RYT8o5TTinxRuPE4aywzl4caLw/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_66 : C (0x5010000000040100000000000000,0x2000000000000000000000000042082401004014040000000000000) :=
  ck 19 "WJvFhryYzi2DdcZTnKY2bGY4U8rJuUl40ssx4xWVcZmeU1hWM9SVnyg9kqzJ4uTJMucqTuMpZWxjfI2Y2HNg4fKjDyxbyPCwxz4042UsqfIXYzHOcOKsY+XjTLKTspjk5TXDk5M4Z5MuS3Esmzlmh8OHOTfGlUdGOZyWyopfFaZLyHmljB2U/GOMzyXiyLj5LHKLJ5JcXG5U8ajmR4smzipb4qlGzDfLKXKLoy2RrivDHDWTx4bOKp3BtONOLWJslnMoyeOcZeUapw8mPkcWhs/JR4xF4+NGXGmM5VyqnKj40dyjNZUnKjXkyW/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_67 : C (0x5000000000440100000000000000,0x2000000000000000000000000002092400000014000000000000000) :=
  ck 21 "TGjZcNg41xuKHxpKzleNTGJ3GjcSzZfGWY4yxnlUm4cxnHKcZONM+SyzKw7KHjZjcZjbkK8nDPE6XFjTuNGxli05ypYPOUXJcPkspy/Fhm45UuM6i0pnMco+KrMJ2m4bG0uUclNyTLsmlR8ZY5cY25TFdJo8WjK3GlNLizHLylmU2aS+SxyF6HyrDYOx+UyV0WXKmnGo8NpT8aY2OVSshb4OxnMa4mymeHTkzGWVkcyPyo8ZWLI7lI8lruGxpNjbjDUyzxmHsv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_68 : C (0x5000080000040500000000000000,0x2000000000000000000000000002092400000414000000000000000) :=
  ck 18 "BMqnMaLLcNporLR4c8mllZNlUryXGOVRcj4s5MrMsPlMsm5SxpnKlyV5JxaXJfFGjsK2U7HjKyrFslp4bJnGZkc4dyp4xmk1pXF8aVjRx5irMWOx4xmnkxzJm4bSbw6STU5yHeUaxrKWTdlRnP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_69 : C (0x5000080000040100000000000000,0x2000000000000000000000000002092400000414400000000000000) :=
  ck 20 "DKyzKacqWhncljZUeTLw6PGTjSsTlxjLxHkp3irKlLir2DzhlmyqTZhzOS3JmylmDvIuNWV8YstjYsp4szJxtlTLDOzlFnJpcOmMzG5yqWTSnXjC8zGLbjSWwbmxrkrKbFnJbisTOo2w43KcWLnJo1kspjy2HGj2MzGbJylcfKplZHWHyOLmGx+NTGJ5HLizypjTKxjym4zPCs5R4vxjYzk2I84cqXY0axaw2WKzx40rMuRxnGg3y4qG4XymZHhy1xjspgunL4qHpOMbM5sjZaGfJLFsq5J+Uo8o8jjsNOcMeG0w7MWfKk2NlXKmVkZspbZZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_70 : C (0x5000000080040100000000000000,0x2000000000000000000000000002092480000414000000000000000) :=
  ck 22 "0mMzjljRrMecWPKiypyuRnKmXymZizLYnJzhzFNxYbjPlEZ2bG8OOOJwZ4sybLH5DXFZ8qmUtk5UcqcSeU3lLKnGZsNlmeRsWeKyrK4xjyONlONxmNjNxlZZM6MuZK2Gnksy+TJyZcynRlLVjjXFZx4pWJ8bhcyxpmNycxos2nEzlHNjxqNuHLKZZNypyrKM8NljmPhrSmjY3GqHcOMtOOVMcZWeNF5WPGmLjjymTlnIuFvw4Z6Uxw7DacZTypXLOMbIrjlSp82ScnFkzw2lcw/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_71 : C (0x5000000002040100000000000000,0x2000000000000000000000000002092480080414000000000000000) :=
  ck 15 "Kxyw7GS5S8jh40suMXK8ZaTYxuY4tJynxloWcVeMYti84ssjj5MwtncOZZGzY2RnHjMcR5Ocp5SnE7B7GhuS3irGxnGOpZymMnljNxmR8vJWmLMrOTK5KdGZLcng8qmVzhiq8mqRxuLXDLlVeGWlUsNnyZlaMzRbg8crypHjeVKxnGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_72 : C (0x5000000000040100000000000000,0x2000000000000000000000000002092480082414000000000000000) :=
  ck 17 "EdMjrGo5ZYtMdkxtE68mHTk8aLWTS8jWHMbkycyTuVipylrLKaZTwrR5eNLJrDsi6VlWXGovFZo03yTOSxcri0TqXjGZy5RscyTmypVjy5HROHNidyaxOWHxalRr8h5k4uTMyNOOTyyqThx8mYZbKWP4jOzFG2McfC2TxlyOmis5XkxVyM2OKzLxi2clOUb8mOMeFWxsNxm5QtsjmnFqPIzlOV4Llxo3GpZyOYY3M4x3KV5Mxjsoc5MzHyi448auNKcxxjSuyZlxWaTjw4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_73 : C (0x5000500000400100000000000000,0x2000000000000000000000000002082000000054000000000000000) :=
  ck 16 "CTqTxmnItiTTnKeFpzwuOMdho8ysWVY48icuT8Rj4szKeHxk4czhlYV5L8HMOZ4Hnb"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_74 : C (0x5000110000400100000000000000,0x2000000000000000000000000002082400000054000000000000000) :=
  ck 17 "BJcNnJONcTrJlRsZ43GG3B4di0eUxo3xmOOVLGHGuMc5HPKVYanhs7lkcS5J+HLB48fDmWYbF4S5UnxaM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_75 : C (0x405000100000400100000000000000,0x2000000000000000000000000002082410000054000000000000000) :=
  ck 18 "CZZkvKsajToLfCuTYmcTsxi1kbOXJOXkqxWPjJXGallU3kzIclWeOVLxw58qYZeJeDlyZjpPhWPDY8bypGxxzjMcbizJseMS5aJ2ccYXF6WL4czJv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_76 : C (0x5000100000400100000000000000,0x2000000000000000000000000402082410000054000000000000000) :=
  ck 18 "ZweODtKZL8pSXGeNLLky1FaZXxTlWKy4q4aylZuNJmXGw1Y4z5VI8a4XGsamcPDiy6LlVg8zxYs455RmVylmVkxrPFm8mZUOyuWGJvG4po1PGNZxo41ldkcyNdKjlG7JZNlMy5LkzrlDWxxpNTMpk/IzhPOTeVNGyVjRtyOUWzK8qY4vhK7IO4xc8qORtka0jbGfCdki24sP8mjM4m4dlUyrOLKTnZRm0nJlZZPhsjODfDYteHKY07jUbGM45V5JTlUy7IycecZhrYsY5N/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_77 : C (0x5040010000400100000000000000,0x2000000000000000000000000002082100000054000000000000000) :=
  ck 15 "MrI43MZjyjJl40qyePJHJtyOZGdYs8G2WMzkrGw+VxlpWlGzIeeUzJspxm4svGZZRqx5hsZ4rZSp3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_78 : C (0x5040000000400100000000000000,0x2000000000000000000000000002082110000054000000000000000) :=
  ck 20 "EljxqmVyjcrDk2kTxlnmTHC5wy8VjG8YpymeVHjMY/DoleLTZM+Q5xzyOU5HGXGp4rhycmPiLVSfKsmVK40r8GjXHG4mlo3DU7DeMa5FOUyk8uUnylJvhWTpcKXjRxmY8m5R41G8O4Oia5yylqNLJpxZllSzzh4sr4dKLxOcOlTOcaVHljWMxzjMuHVJ40pZdC3jxocVk+JtHxh4nLlyLlDbKca4bSeNky4qzJlOWXFr8Y5KspWeMofjSo4O8bI44zJkfheTLyo24mXGWVxjWYblJnHPjLRv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_79 : C (0x5000000001400100000000000000,0x20000000000000000000000000020c2100000054000000000000000) :=
  ck 17 "UjlcHJeYOTTnDOL5GnKLkucheM4rJ8jjfB4zlBs4y8OlZV8mOSnotWVGsnRqfGD4NZLPJY68RlOTMvEbcVuMcOeGcbKwnY0mssp5TMvB+S0UuxsqTmMl5JyfyjZTDnkw85MxNsoc6coq5SzMTZsmY5LxvlMnRWTw7Kk2ZNK4pziVmNkuyjvhyOVyOTysY2ZYz5UsOSl/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_80 : C (0x5000000000400110000000000000,0x20000000000000000000000000020c2100001054000000000000000) :=
  ck 19 "Lsmck8ZalZY2LJbKZ8TibkzY2KnJrGyZa5JNlwbk8XwzhnHkzhsdOUaeUcpyly8mOLFjcqouG4+UqsZnxpjkl5HGks8VYpuRmXOMPLMqziwujyb4aw5LHJ8OaL8aqOWC5XjlKsxY1uDPIzlynJnkxxjOcrFONmTHlLjK3KYbLOMtKfkqUxx8WOOSx8OZHjONpLGlfkcjWk1ylnxllJnjKw24xGdw5XlKNjllwa4zkxyvhccYseG8ppMN4x8k4tlTH5Rw2xTOkuVnGjkV/KpHG5RVscuHGx5KcyZeUY7KOR4s8mYyy5WeHRjXGTcZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_81 : C (0x4005000000000400100000000000000,0x20000000000000000000000000020c2100001054010000000000000) :=
  ck 18 "BcORPymTWG0MfkXJheNxWPhnTKyPxaCtox8qSsfFkqn5SYtkfGjk/GOHG2itC08OYzhnjM+HGXGPI2S0uTHMvxlQvKuNTKZ5WMxzhyGzyZNoznlQ3KYbc4ysZxlPI5xbFlRxM6N5Mj5cNpNlfGlJmTzG4yyymjwreTUWXKyM5PimsrB6WLylNjsV4nDqLYynJ8WizRms4Z3JGeMyeeKbEx4zyo7Gj4jyMuXJZlGycuWLNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_82 : C (0x1000005000000000400100000000000000,0x20000000000000000000000040020c2100001054010000000000000) :=
  ck 20 "zJMp4rxhtYecOSs5U4Y8ZvKMW4dYw88Jc5HGeTKw8bKRuN8MxOcaeMuTZQ3FKznKqoV+MOxnHDsTLslS6Ucl5xpmHeNUbGyZxhtmZlJnfGViuLjI8NlWM8ZuHJXKVthVaMsbyyjS6cHG45VS4fhppycuSorplk8LF5ij+U0rJp0MzK8pVOj8kpnjIyuLL2F4pH4ceMVZZw1OOYnxli5NvGknlNI3C8TlG+TGTxZkxrjLGrwxrGOfkyNlnGOQvjyY+TGWxcTxUuTjHFnCvyTOT5KPI6UlxmfGUPllLjyqHaM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_83 : C (0x400000045000000000400100000000000000,0x20000000000000000000010040020c2100001054010000000000000) :=
  ck 15 "EWOTPJsVhlOw6nhc8aLkcs41kspzkcbDmVyOWJel8UZyuSZ5HHJh8k3iypzw2VlGZ5TJzi8ZkzMqv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_84 : C (0x400000005000000000400100000000000000,0x20000000000000000000010040420c2100001054010000000000000) :=
  ck 18 "GaTMpTxrlgzOPGLjuMYN4c5yiufFmOVh2NHC6Nw+FZjHsM5OTcovKY44rGeNM+NScHK5I/GljVSyuTTPjUSfA/EdGZ4sNtGuPDjlWMcOw/Csca43wPk45MeGWdGbjDlGzyk5VhnSPwdpYzOR1x8ORnk2LOVUcmU8scqWVPjTMlODpyc5TwviMbcOTcjleVVQs5xjHYczJzDY3iPDcvLJcmOOWFzOM+UZsOZMryG2M2NmScazyG2UrJ4bcZTMp5SXFbxpljM4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_85 : C (0x40000000000005000000000400100000000001000,0x20000000000000000004010040020c2100001054010000000000000) :=
  ck 20 "0zGxbGmxjpMuTSeZwbZjKvGSXXKScXjyinOMeNLhtRuMZeMbLlMlmcbGWaM8oyyuVlw05Z8h40uVThppxcuSbMWpxnkcltHjMycm5GycmnJkzk3JmjPDllPkzGpk3GyjOONGeTNxmplWU1vGOUG7k4LxjysjOYfjRxo8a0XGjcY+GyTPHJWcp4zSjxhXjw6xlcfDYj5NHOMrGOK3kyysbJo3DmeSzLIvDYpzjjWyZl5JcmVhayyPk3FmZHaVJzjPI5o5xqVsXixqnGpU8bGi55KzMnHFZyjNOZU8OWHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_86 : C (0x5000000000400100000000001000,0x20000000000000400004010040020c2100001054010000000000000) :=
  ck 21 "BQ5Y8o5UtylGrK8pLjJ2NMXZTMvGONjU5NHlSp0qLL8ZWimXFnkzLkbMPlQ8kyuxlypOMeN4WOPGZnDWRXkdxmJnMfjTKcacsZOLsTmThtOM8mTllTVhsrixzjLGq5Syqcai2Rs/FZlM4zHjDlcayT5MXKZeStFnJmfGWizGsaZZ5Szk0bHkscz4UzxxLHlOTRpyZxvB5VyTSnxNh0xuRxuPkpk2K0vGorsmcNTpWZ4ypyozim3GFjZxsZ4cLYzeMlYt/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_87 : C (0x100000000005000000000400100000000000000,0x20000000000000000004010040020c2100001054010000000001000) :=
  ck 18 "MpyZZllPGNk2XFk5cOHcjOHOTijcmeUaOM8WhszyymmfE45VHKeS0pWHPKjcmNOTMfJlylceHGM43DZWTeE43MZh/Fi2LJnjLmK0yZUeOXiw5ytGOk4zPI5Zbhwm8w5xuJy0ZXGL8Wlhyxp4cpyybKZyxmTK5PJpTFZnZG2U1Gr4NyGfMOxmZPJmeSXFsrI6NY+RcZyNzFmYXxlORuVLK8M5OU4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_88 : C (0x40000000000005800000000400100000000000000,0x20000000000000001004010040020c2100001054010000000001000) :=
  ck 15 "RzDLOXMTGfGVh40uMpXKnKZj8jLpJZyXnIc6HReTTh3GMzk2TizQt7GZYzHjUuVX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_89 : C (0x40000000000205000000000400100000000000000,0x20000000000000001004010040028c2100001054010000000001000) :=
  ck 14 "RscjG4zwypymTY3lxmVMc5Hjxo4vGJ2ZNNks8OjGMflQ+VUZazP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_90 : C (0x40000000000005000000000400100000000000000,0x20000000000000001004010042028c2100001054010000000001000) :=
  ck 20 "UbJnKmU5OcOY5LjNhqxnG8k6nJY5TOVcVOZS4008Y8aVjJyOeOMxuTRsdkzGlOY3KnFozY3GyuU0pMzNjRmTPG45SfGxaWNci8Ti/CzjOZScZyWyjWxmxY5jTTxksp8mk2M5M+RxjlyplM5wceLsWY0zxpmZjwdnxZZjS0o+LKypymWTw6ZU5U4cx5TS8MzlS42N41MZjTco2HNlcOZlRbjRnjPFpaU+UlxWaTymZU3GjlcWV4bMsbJp4cZjSvGbFM448k5yLSy5NjR8qjKceSuTPGWM2SbjPI5MeY4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_91 : C (0x5000000000400100000000000000,0x20000000000000401004010040020c2100001054010000000001000) :=
  ck 17 "BFrC2HsqD5J8oOeRw8uNKc8amkcTqmHwu8ouDnlONNKyuSLXJuMzPI2Lk0G1jxcljRvw6UOcnjRnGXkzFxZsqLyo8eRpXLJjcyM5Ky/GKyuNOUOco3jkNjM3Lix4yYthZzxlVk8qlpG0WN8maY+TKnDHmGzw2lyLOT4jxmM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_92 : C (0x5000400005000100000000000000,0x2000000000000000000000000002082000000454000000000000000) :=
  ck 19 "EVSxx48HxjrDjyqJ40sW2HMj2Jk84Zk8Zkn8i2Mzks5MzHKVxw68OmTLDlMeUY8Z8otlyl5DwtjNyjZZSx8qcqZh05jWH40NjnLIl42SzjyLWsaXw6VLKcZyTo+UT1FTpXkh5xxlixfFnOUPIp5PKxWrkpLZWNwc7KOW4cLky5TNxjkrMZbPGjqLmSzM4bLvGGXFjYXOE5nwcy+NEvGxYy8lZh3i0nJWLPGY3GlONY4+KcZH4cyY4bNxkszxpmNlOJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_93 : C (0x5000400004000110000000000000,0x2000000000000000000000000002082000001454000000000000000) :=
  ck 14 "webDpPDpxpHGng8Z3B1OM0csY5TPKlZXlSTZXSj8kzG4yrFY8uMxlxLLyaLw2J/GTOS4NnKukOysNv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_94 : C (0x100000000005000400004000100000100000000,0x2000000000000000000000000002082000001454010000000000000) :=
  ck 15 "UxjxspOcaTiXjGM5XkqyovjJZ8minM5hm0OxnyoeM5Mpcl4rKxnJSubiycZzg1zGvJYzipzjSfGWKbD0acOLuMmxS8pjeTGjyk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_95 : C (0x5000400004000100000100000000,0x2000000000000000100000000002082000001454010000000000000) :=
  ck 21 "BJj0mlsjizhnwbGeTykbSZeVlM2D00meTRxplxjxppw1Kyej4cPKwzOyZylVNkuTkdwrlJuN4VssjmOF48pJysy4y3IdOWPjSzKWF2XKWY5WUbjxmTmUcsvGoWmePGZ5NE41xY2OZM8Y7Cp045TfKTTZhsnKOOeNHMcxqcmZjNxozONS41jS+FxylnLJZmYs41lxZPJOHQu5nkU4y8HlcZRs48ONJxjM4+MnMjYy+R0xmGf8ZjljDc5MZWStyjlSfhzFY42cTlwzh4+SypOLG8Ocg84+TNFi5yf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_96 : C (0x100000000005000400004000100040000000000,0x2000000000000000000000000002082000001454010000100000000) :=
  ck 18 "BKWcVlljY0y45yjjo3FNTKrmxkw7MsbKeGOw+KcyuTKpcnKo5fJLSeLFpPGVsmbhlxFz4yWseLRxqcaOjN8ljjGtFacNjcVNOU4vKPh0Y5XjHLKlcaNifHGeNJbGyfKYPZHKzizJlcUbx40NpVxkvGNxouf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_97 : C (0x10000000000000005000400004000100040000000000,0x2000000000000000100000000002082000001454010000100000000) :=
  ck 18 "BUOUw+RspmzxThtlNHGVPk0nyY1LozyWkmdjLZkcpsa8YrKyw5OL41JqzjMmLY3KOyTpNpXyTlpGqOeNLii3SO0TpR5U8WZi+UZsZNPlJ0alypZyZZOZONTSzlNxpZLcpl5THFM2OcVOyfI6M4xxtJmXlTJpi/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_98 : C (0x5000400004000100040000000000,0x2000000000010000100000000002082000001454010000100000000) :=
  ck 19 "RqpNxPGnIc44y4K/KNpVclmVTlStOUtyOTYnZLONRpcY5eKjcZxuVw5S4cVN4bGPI+LSmlPjRpUrPFiuVhnM5xZY6fFmOVRlnLOMceNMM7isjPGXGZZT8Y2UeUsycZZyOOXGVOTLiz4ZZitOM3JZZk3lLSTsbJaNOU4c8TjZlnlMcplWcpjkdKvFlHjjONxTMxnic4bT8ZOYx4zkY44fHKuJycmU4azO4WjHw44nyTHw44+JnLinJWOM2HS8ovC2Nf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_99 : C (0x5000400004000100000000001000,0x2000000000000000000000000002082000001454010040100000000) :=
  ck 17 "0aWwyczjY8YuTOOcYsbZTLJ8NjjI/KMuMbyOS0yZxZ5MppyLxWVLjcZ4xmcF5k2yaPkacljyaw/KY2OLRpPFnGlVmeLLQ2pOU0vEe5I2HPJo2LK8WZ5SxcWNcacqHM+KlizOMyypnysaT4xWzKY1Of"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_100 : C (0x5000400004000100000000000000,0x2000000000000000000000000002082000001454010040100001000) :=
  ck 19 "KnFZOlMbsOOTJycWy5RNluHyjYrjNKcZPJ5HRcpjsxnxkblhcXSXyjMyxuROmco6TOeKg+Q/JnKyZeTJw45bGljPGllnPGaOUlpxaXilh2ZyPlRmPIdh15MZyyZplM/JTmHRnJS5eRPGHR8qmj5UnM8UtlSsbKqUfKs5JbGzDaNT0XlKyxOWR8ZXlMp5RlYc8qTsSepWLyWW5UNjkuGzY02MnxqkuM8pkzpVPi0lWxWxyMeKbLcYzNpHcmoO3GTNnyis5K0pnHjkcrlRWk3FOYx8llblLKjpjNxWTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_101 : C (0x5000400001000500000000000000,0x2000000000000000000000000002082000004454000000000000000) :=
  ck 19 "BRjNrJcWlk2Y0eM8jjTlcqrJk5lYlitxy4zTjI2xmbkZPK8o6THjjVJmcnicxVjcY4b5HGcmNHg23JY8pWOPjRZlyM5yuUW0lwtryWWg9DblKZceHDnxLismjbjZZSzGM8ZmcbE540jnMmbjTMxWsaHNPKMuOUy+MjbDxcsZMq4c4yvkyxpyo8Vk3Jk5NY3iwto1xWci7Jqk0NjTOXGc5cosc5TRqzw5nif"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_102 : C (0x5000400001000110040000000000,0x2000000000000000000000000002082000004454400000000000000) :=
  ck 16 "GysZnGlisWxqc5OTJvGLmRx5JnYrHG8amMbLlRiPsXitK0ZysmK7xS6RnTGzlHSvITx5RPJjyaUr4yv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_103 : C (0x5000400001000100040000010000,0x2000000000000000000000000002082000004454410000000000000) :=
  ck 18 "TRi3E2NYN4yyXLxZkbOOMy40xm5ScZxZ4sactKfJk2LOMeMxnJlNyV4w8bMcbyjG4nSeSZjXKWcmNleTcpZjMriqONxZj5LMeMk5jxmNjOMbPCx4eVwzlY3KZuUU5PKONHyZNlsjpvIrky0uZRuNMcaeSZzG0Zj4qszJm8qmYbZSpnD5NHVOGcrJuMxjw6WPGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_104 : C (0x5000400001000100040000000000,0x2000000000000000000000000002082000004454410000000010000) :=
  ck 19 "XGVPGcVnGHLyThsrknYzknMmyjj4a0xbGU+NKjzylKrmMdlG8LLOTMN4bxk5jRmcXgzs2LMWOcsmPyY1OWNK2R1xJ4eLUbGG5sjo+TRnGcbilXMTpxuDU8aM3JjnlKWTlmTPDUxsq4pxvGOmRtlHLyFtZTYnOMscbGpcuE7SnlPlGZljRyL8cppXI2K28KY3jknkcqZymxlWXGpk1uRy4w8pPGpSt5UcXGysZk8ZjcYtpizlUtxZkuXGW5MZcNbGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_105 : C (0x5000400001000100000004000000,0x2000000000000000000000000002082000004454400040000000000) :=
  ck 19 "ClzGVFvKWZhzlyY45RlPKV4ZccalY7yi5MyaTxaPkm8o5jOYrGXKZWR+MxymOi1lNit5GxOzJZWWUylTZymPwtlONPGHSsuSvFkbidXhnJzKZw4tO8F5mJxnOUOyT4bIueRxsbGKXkm8jZZPGOTNLjTjMsVcmcuUzGc4xxfkxpTxcjaHLlNKZfGZM5Mzh3iymyjOS3Cyuxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_106 : C (0x5000400001000100000000000000,0x2000000000000000000000000002082000004454400040004000000) :=
  ck 22 "DGxo8mxTZVGti2VOUrKqzGcO4sjWw5nJY+LMi9yqaLG2VyWjFxk+UbkvFVpUxmeSdlOPJpLZVjG5NjHTKsY41uMzVWVKYrzlRlmccZN40sxspJ4zcpOVbE5OTky2Rz5I7JZk2cPJZPxMpleLMxhyuZM5NxpnGppSe4cjnGTOVZTeKU3KzGlmtxG4zhcp4sxNsk5yNM5VnjMrYsLkuXDHlONclG5Zk+UsZk5nFaVxY5M6XkpwryXKF3JpHNin8Yc5KczHKTN4xcVZyXk0uRysjZKeRyvJTjOWNyWVk42UsaeNcLpPA+HZL5LMM6TylbGlM4xnwrjHOZG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_107 : C (0x5000400010000110000000000000,0x2000000000000000000000000002082000005454000000000000000) :=
  ck 14 "UcOM8k6JXHxpTk4zMayvB4yzg8OPjMxmVTxsbxMHjdkzKM49cWG2MZpbI6RfisspyanjLKk2K/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_108 : C (0x400000005000400010000100000000000000,0x2000000000000000000000000002082000005454010000000000000) :=
  ck 19 "BRxxOOTyYzyYnK40Y/E0a8GybklTyk8vDqjjQ5yWGz4xcTji8ZwOecmXg5K5HLJnxZZRx8lOcZqHZN4snKZ0o2NcWvJilsuVOScZyo4x8q5UyNycmi2VUxlas8VjjivDTh4Wl3im0rGk408WlOM5U+RccMpzjHxZit8k2Mcay42LHSk05XKjmUr4zlUuURncOHNi2PGpcaOjLPFZeJcKXyLjY8mh1k8Zkvk0nKMW5jcobllyZmTixzwzY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_109 : C (0x5000400010000100000000000000,0x2000000000000000000400000002082000005454010000000000000) :=
  ck 18 "KyjOyWPGk0eU07FkXlUeRzGyqNPJjjQ4vyWFuTM+GcOw0uVlcji3Gix4bHjSmZ+HHMnC/I4tiTU5eSMrNl4ZHLlYfFlLk54qL4tQvKVjLsPC8NLxSs6UblG+R0xbGHieLPGVTjnJLlHcmjTGynjFyZnypJ5TLj8OiPLhpJPw+UNbjFjYZ3GT5JbGsmWKXFWc4yZHh8fDYZy5SvCePhzUjnJKeTlLKxp5JZxYfeMOnGZUmw8p5TLJmY1sWXFmLfFlRyxbyVONkyuMk3K4w2yaStyOPxapTLDaPJ5LKPDrDaVT/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_110 : C (0x5000400020100100000000000000,0x2000000000000000000000000002082000015454000000000000000) :=
  ck 17 "xWR408jY8mNmYcrG5GynxYiu4rcpjlZkctlLHHjMyp5HNJxZjlTin4zMcXFjNclc4ylYyvKH5E488ZUnGxXIzrkZWcK08PGmZPlQ5TzEynPk8Zpk1lJnFpOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_111 : C (0x5000400000100100000000000000,0x2000000000000000000000000002082000035454000000000000000) :=
  ck 21 "Q2TSvLGmFzsHwPZyZkN4XylTnGqkW5TK5FsNxY2DvDOZZHZVjGHnGK+HDjxvFmOD5HMljeVLlKtLGxnGZ5I2Uv5VFsibynlTDlXGjLGXjNyVOH5VKo1WTZLxabxTE+ZOJacXlMrJyrDYZ45HPFs8kcqcObB2uKeVMc4YznGU2WG+TJ5RWG8OOM4zYrTGWj9jFXFbGJ5xzGQ5Vx0peMqPKpTPLl4axqGXI7wesWpRuUPf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_112 : C (0x5000401002000100000000000000,0x2000000000000000000000000002082000015554000000000000000) :=
  ck 18 "FKdFjsJW2JtLYfDZY5k8oXHDjuDcrw5YxcuJpWNXGN5RyZcxnylM5pK42G2TTKPJwrp5LSsLTylspPiaNlyY7KpS5Ub5HSsk3KTkxuT8mNUkvF5TJxmrMeMTbDuRpVK8VNs8pHHSrJjjOeGymMy408slZUy+SzGDnHxOyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_113 : C (0x5000401000800100000000000000,0x2000000000000000000000000002082000017554000000000000000) :=
  ck 20 "EclmcqTjOTKXTyYXcpM6Sxx0bkxp4lrHyaNi4w3JsYXjHXhlVY8ZXHw6ZZFsnkpnTI7kbDkWx9xjOTNjOUljxY+UxizlML5cY1jcleMZyNjxxmyi5knOeMZsWdG1KbDbBuWPKZTlWPFOU5ORrH8OLLlZWMnFxo3KaKcnlbixjysaU8pHcYvktKPLG8ZYcblJqh3DY7JWU5l5RyZTT5P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_114 : C (0x5000401000200100000000000000,0x2000000000000000000000000002082000017d54000000000000000) :=
  ck 19 "BkcleNVlReGcWXDLuTRZcjZsjuMMucjacqNnZMXKZKaeNVjXGHoeTH8mWM4xynjMZssZY4PM8mNmTM8qWG40uxjkfhxw2kZ3KY8pmVyaVleVKrIrbKOfJlo2MZyk3Ga5DlypbGYeclhyleTWTPFlTnlHDjR54ssjclmPkmM5knOcUeVnIzlY3GPh0jlcTsakstkx/JHMs2VTmMuUzTNJuUqM8pZXPIzjZjjHDajSa8RtyNycoqPNlSyr4nGyY48luVKhtky8xo4rHyNZV5NLP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_115 : C (0x5000401000000100000000000000,0x2000000000000000000000000002082000017f54000000000000000) :=
  ck 17 "DUw8aMyuSszyVjSj8mi6FPGly8qjM5cjlU5FeNksY2ThtNKLWcWlT8ljZSfGpDvxORpsOy4zKZ5NJzMZcVq4xssWNTpcaLPkZG3GqU48mMbmU0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_116 : C (0x5000404002000100000000000000,0x2000000000000000000000000002082001015554000000000000000) :=
  ck 17 "1UmsaOHxymxmUsnlUyceTOSlyyjM40bh0vGOMzk0+VHKNmNyi5mNymTcpOLVZw5UnR5Yw2XMp/JjKeVGZYeNj5Rs5Kx8ZlLirMeTHkzSxpmOMc8aWMbnlMmcPGWM5wm2PjUco8lplcnxDck+NUYrzD5C3GNZw8OM45yo2G4tMpleK0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_117 : C (0x5000404000000100000000000000,0x2000000000000000000000000002082001017554000000000000000) :=
  ck 19 "VDtMWcVlZclpzEPsqU6Hi0q0O4XNkZeTMyuUnPGlkj45GzGsuS40bSovKlOZU5Y8M6FtceR0mU+SNljclmUqc4rcuVLJxsWVWUnOVMfxpox5VKHOV4scc4aM3MNnGUeUs40w+UfDmJlcj4dJ5Q/icsZHh2S0ynHOKysbypivBsxtyNJnDuQ+SclO4dUnGlnFZlvxo2NK5FrkyxmjeDsZjjM6PJZnKMzlbk0k4eeTHFjcY2NJuxlhs8o1f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_118 : C (0x5000400000000100000000000000,0x2000000000000000000000000002082005015554000000000000000) :=
  ck 16 "MyZxnJmMsc5Jc4x8TJzki5T4qcNlPixcZTnC/GOjORxOZ5M5DWXGxrFw4+NLJljU8mLlcqTjfE5TlZHg48XGXGOHD3kLYnLyHsWobLHhxzxmNlRjjdkxnJxY2b4OMs4cLxjfBuHTgnzocWyZZeNGoby/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_119 : C (0x5010010004000100000000000000,0x2000000000000000000000000002082400000454000000000000000) :=
  ck 20 "MY8ynI7GQ3cZmUNXkx5XFlZDZXHylLjTNI428pUuJycZV5Mp4ZPJXkysLo3JjVpZsakzxk1ljUcfilZyVmcOpnxlmijcZxXjMyjaweUbPlMcxlTyZGz8ZLkXkYfjFw3ksxxco2Nw+TKyOLzGPxlaM41DuTK4pxpbkxo3Dv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_120 : C (0x5010004004000100000000000000,0x2000000000000000000000000002082410000454000000000000000) :=
  ck 20 "zNKY8ZY5SOx4njMnTxjZLNkssZnyM42Tga+VFnIvGWU24dC3DbxLHUcVllTpZN5SnMNWw45ox3JmnKHmT41TGasjjmXDWNLitxpM8nhybSsmZymOGy4zHw5NyllTZLKTnFp5TMbRbi1eI2MeM8ZNGuNyXwynLhpjzIzLsWZxpY+Mmcj5TDxnHxmLOQ4tLxblQ8OceLFw8yjyk7xqmicpclY2SvkHdJlPLpStFsnGYctitw6U8ajj5MV0lWcapsS47Ki/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_121 : C (0x5010002004000100000000000000,0x2000000000000000000000000002082414000454000000000000000) :=
  ck 20 "FZzKNlieRsbFTjyWY/I5NkzjKcaeSnHw5h4VzI54ccJ8lacnGS/JHLOSco3MOeUyOSzy8k6U05TixxXHJmVxnDmHaNeFplNylYzyaOnIdo3hk1xsmZNZNxo1mV4zI4yrOVN4xlxOVlLsmLlcZjvGmkekxPLlMmxyOo5PGY2TZZw5nGWZhlcZnONOOUpzPKVOPJk5l5Sm0zDZpcPJaJzizkV3JjWPkyXGbKmY5Sk8Uzw58lZHjS41lR8YuGcvlGPFjymM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_122 : C (0x5010000004000100000000000000,0x2000000000000000000000000002082416000454000000000000000) :=
  ck 21 "MorWSPyY6TS48WJZ5UqaxLOyp4sZw7ONRWPGs4lyca8maNkxzjLI5LlcaUecmNONxjYtOTKmeFYePOHLGXlRcvlSXHE8WVnI4bsZTSvxpjMo2xpky5GrKuyY4xbyDueTGpjTjHkycdidyZcOi8mMo5uhy+MyVk8csrKmeMbKbKNbGZVlHXKYvGmWLNk+GycThvKk47Fm5RZmTyVk8WR0ZvDoxaT2RyfyYeTRuNMaPkpcbGS8eKsmxjM+LGbFRp5lcWH4w2PRY2ZVM5k4yfJozLZUacspqeTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_123 : C (0x5010000001000500000000000000,0x2000000000000000000000000002082400004454000000000000000) :=
  ck 16 "1JcllZw5RnlHMbhyLhvI8NjPF8ZlRuMprJD3ica2VQ8jlRy5Tw5J43Kk8OV8aHOOGS8eVWMsjlKdxLleVMlZxZWcThziz40HqNlOcqMxy8Ok1jbyOlTMrpkxynGeSajk8WWjyTZcNh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_124 : C (0x5010000000000500000000000000,0x2000000000000000000000000002082400005454000000000000000) :=
  ck 20 "MOylC+MZx8WSNnF42HNTDjyYznwtJxPHGWXmOMjYbj5hzGYznyTHlG4dMZzlJw45Vkst5GyZmcaONinyU4zlRsfG5MjmOMxvKlJW4eNK8VplNMOeNR5RW+RxsxnJjxOXKLfGlYyrkZxOcrFlLsjZHsOReMb5I5PGpmcZlxMuLT5LMljWMxpM4zi3kzLxo4yvJmVYtkzlNOUbfKaMlXHjY4yycaozcORtHkbymljOXCdxmDzi4bHPjFyyjVh3IvBnlT5TDHxZllKzPBn8LlK2WEzxmTspXlBz5GqxbDf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_125 : C (0x5010000010000104000000000000,0x2000000000000000000000000002082400004454400000000000000) :=
  ck 17 "5xjcsOjY4OxnI54PwuYHbGnJoXMu4xTjjeNTGhvFZw6fItlMrZMZcZjZK2VjeI8GysV3hzylTjHOUaxWUcm8ZyVhd5GncWk0W4cq5RzGjLGeOT4srJcYm2ORfKZJyX4zDjxjUmcvCeUtHLnDaKeVf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_126 : C (0x5010000000100104000000000000,0x2000000000000000000000000002082400014454400000000000000) :=
  ck 12 "MY2Y0rxk4c8OWOTJeRnjDZxqeGTyWnKuSMrv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_127 : C (0x5010000001000104000000000000,0x2000000000000000000000000002082400014554400000000000000) :=
  ck 18 "BTMmXSqktiY8yuM0pxcXylTTOYnLGcWmXF8pZMzJLjcZuMrSPGnPGMbGpnG5GyxpnjLHjLSZnMjj40cnGLo4vJLY+RbGsyylOknLnGZTlblRdFlmPKw6Tyo5PKllNPGis5WNH40sbBdjymf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_128 : C (0x5010000000000104000000000000,0x2000000000000000000000000002082400015554400000000000000) :=
  ck 19 "VJyZclpidOKmNcY8ryOHTlYxzkcqyWXHimxbGi2TXJjizJs4sryjSxSeXj5RaXC2PMmpVLxOVOlRzyo2YzjJdZOGs8akbYbNlNHK8YeUzM4xzlMszhs+LGw8ONhzxaUyXxqlcjWVlLJzkuY5KXOHyZNE3i0aXJuOU6UxcZxuTPBrNlWUxZZsmPlMeTUvyWUnKyeSZTG5PRo4fI+HJZiecsrGlh3DiecpWReTPJjOU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_129 : C (0x5014000000000140000000000000,0x2000000000000000000000000002082400004454404000000000000) :=
  ck 12 "1DmM3I7B6w5lLYfGOLkzizlGpcpjN8WWWUqcZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_130 : C (0x45010000000000140000000000000,0x2000000000000000000000000002086400004454404000000000000) :=
  ck 14 "BYNzmD0fMSeVRyVvB42KcOwbkz4tI48f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_131 : C (0x4005010000000000140000000000000,0x2000000000000000000000000042086400004454404000000000000) :=
  ck 16 "aXDsmnJR4l0Mtl8R4eOVZUpyY/JaGw+NMS3RniY3KpnLk1DrGxnyWWG8HmOHKs4yyuVKM7B58RlzlMlxxinjM+NMWxlZxaeTKlOUx6Vh0p8NM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_132 : C (0x5010000000000140000000000000,0x2000000000000000000000004042086400004454404000000000000) :=
  ck 19 "BNMmF2LbAu8YdyrJNkdjLyo0nlDxsTuTLFbcTLk2mNOTLyqQ7jUs4nE8ZHvGZG4zJZnOUacmH4zSpV0UbrGFrI/KpmWTDO5TPC0meMuNuUVnJmNibM5U8pGzHPGSvFinGlsvEbmSfJUsnhmcb8aNHC2LnCsmnjMLfKqcleVGY4eXKNxbjUY2wxl4XKPzhqrYabMWywraZXGmMW2cLY5NcpMc4sazkW3GZktWM1km5RxbGrJbw4zGNzlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_133 : C (0x5014000000000100000000000000,0x2000000000000000000000000002082400004454444000000000000) :=
  ck 15 "YtOwtjHslMeNOKuI55LJrFmWTxmbypMeVkWNymjnisaxo9yjZVjJ8mTU4yOxY4z5Fjwx+HMnHFsLmcWqJj/GMTj4cxbFsmrlI+HGycjlyHsZHYbY2Mmx+LFxjyWZGzGW+DcWyhfKmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_134 : C (0x5010004000000100040000000000,0x2000000000000000000000000002086400004454444000000000000) :=
  ck 19 "BNIsp4i8p40M7nKY4jOXiplxyjYznlGqcOaHPil0meRjwfKcamY8OLLFuLRtKeLPJM4nlTF8mY2MxrnksnGXGlNUx58pmS05Sa2SmyZw+Jxw5nGrymNHjKyj5MHbknMpjyWUtFeNGyZ8pjjyHmOLitKl55LJw2F4zxZU8jnGMnhxmbkzG/BpeVibZk0VjyscpVlxjcuSsVjZXOUxyNyOU7KliN5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_135 : C (0x5010004000000100000000000000,0x2000000000000000000000000002086400004454444040000000000) :=
  ck 18 "JZPDcWjLknDrycTGV4N0N4blMjYy7jKdJMusleKVKy6NyqHDlfyY0bGzKeNlRxjcloz4bDslZTxqVOLxHJ5yNY8pjZSnOFZym41UbLhycafJobYjsmbZVLKpnKnGeUdPGYuZNaLZjVHFk8+UWZxmnLMZM4sfKNOZGy2WOLMrwdjjZRcTPOVNh2MpS04fGY8o5Y3w5lWUq0yovjGyXh1J8TlpD5ylStGZ2MppcsuJyybJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_136 : C (0x5010000000000100000000000000,0x2000000000000000000000000002086404004454444000000000000) :=
  ck 16 "BZdKljXKKNzFxVjSsd4tDplg84fjcSo+KacuVxg2ZMbykrNjnKZG4xZ+jEZ4bPDZlK08ZWZWVKW3JlNjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_137 : C (0x5001010004000100000000000000,0x2000000000000000000000000002092400000454000000000000000) :=
  ck 16 "BMacLWsaLcKXS5lHw0o+J5LyOM5MzE7jjNOSWUrJvjMmchs8WKfjHDY5S8xL8amHHDaxqeMljyx5TC3DPDWZ8pWDXJw1LHjYz5Q5S1M8Rs8U40rjeLKnGWZNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_138 : C (0x5000210004000100000000000000,0x2000000000000000000000000002093400000454000000000000000) :=
  ck 17 "MZcpcai2LEy+ScyeLMbDxaHTzykzlMrk4saNxeVKDzxWZVyS8aTuU0pnKmpirS/JUxnkynHJuGdFZ5McrhzD8i04mPOLGTOcY5yo41i+NGYdkq8OWS08YzfGaVHLk4cOclU5uFxypPKMuRuUq8ZmOw4+MzJjOxnDjZw6Gxc+HScnKw5hy7By1kuf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_139 : C (0x5000810004000100000000000000,0x2000000000000000000000000002093600000454000000000000000) :=
  ck 17 "0jlPGPI8Li44ssm8qNjlORcauHcLjHYbE5nlLSlcuMcxpXGj4sypcYe8ZZM5SXONLGmHlG8ZNeHJmxWM8ZHYzySsXPg7I2yMujLxjvJOWTKsPlTjUxmeTNKVsnGNZXGnkcjtHGYuco2TZNyOVo1yaRxuhvxOM6KrQ2cYzjOVymaLLeHUqXK5Ko3LkzI2OVTxpWOY2NcaWRnQ3lZM/DHY2YzJy4PGV5G0rKcLmHK41w5lZweO5TJpmdLhnKnP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_140 : C (0x5000010004000100000000000000,0x2000000000000000000000000002093e00000454000000000000000) :=
  ck 24 "DTHBtmcSrWMlPJXjLMY+TMqZzYszGypXDW4sY3LEtniPK0h40NbTLyouY3IxeXGMeLYbwuJcuOS+QeYzyanDhuJi3keNSy8ljks1D8licyqeKdK4O0rG+HJNKNuXGcY1qymYthzhnG400cZjyfGVYnHMO4rJZ4xyPKWMt+MOcjsaZOWVxTOXCs5yY+UbDnHB7KZRaxzxorMp5JeVRy8NjOLyMcnlMw8bi0xzvKlMm41DuFjnKkx+B8ljzP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_141 : C (0x5000010000200500000000000000,0x2000000000000000000000000002092400004454000000000000000) :=
  ck 18 "DGyyVxmY2VjZUqjOXJk3kqZzw5K5Syh3DlZV5MsbG2VjJmzK8qYcZ4dDrHBt5SdI+VR8Nli1LiNkfKZjcPG5Yycspx8ZHllK4asaYfJaeUy40Oxo4dfJZlTjMbkdGuDrYc5NUeUsnSWWUnYc8ZjyamYzTlLJrlOWN4w7Jpo8rhsczKxksnlWXisbKM7Gf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_142 : C (0x5000010000800500000000000000,0x2000000000000000000000000002092400004654000000000000000) :=
  ck 16 "BGdHGaWxYcnyNRcluJXMnkzxo2mDlyWTx4x408iNbkR40eS9g4/KGXI6LeUy4dHyUmyTtixjy4yOLOGy8ZmclnxOJ4syNnGrkbG4qnSxpmyeSOZcZYc8psLk3kqVbMpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_143 : C (0x5000010000000500000000000000,0x2000000000000000000000000002092400004e54000000000000000) :=
  ck 18 "xXHGXJOjOSfGZjOR4ycsaWw54zI3GlONxmMbY8aOyjMx2JdHhzkflRjcsXE5T4XMT0Q3yWfKjMPhcG+RzLHlSyuQuRxrweMy4j8qeG0aH4yZlxZsNpTwbirWPk0gvG48U5cUeTjXI5UrosfwrOLkrlGoZeFx2NMaT8mJ4tyk5nkY2OPDNnJo2YxZ+NMbSmxsU5VmVUZylc8lllLh0zOLLHLLcpWVhiueJ2N5Spcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_144 : C (0x5000014000000104000000000000,0x2000000000000000000000000002092400004454400000000000000) :=
  ck 16 "DQ2jXKcpjXKlmSeLGxzwtitymWMOco7cmOUzhyXjR0njGmVfKoOc5LLlKcaXw5YbHg84f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_145 : C (0x5000014000000100000400000000,0x2000000000000000000000000002092400004454404000000000000) :=
  ck 18 "ao8lPMlmHjnGNjizHFOcri3GZWVlJ2K5WNMrGmcy5GjxlyV8TjWNwuNKzpTMGyuV5KxmcynmHHGcnPC6kssnhyZovIrZcpmWFnxabgtsuNHSycmHbLxkbKdOM0caqXinMlOWclrQ+GzGZNqcjspsWPw2TMp40rkZyuSXK5HKyv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_146 : C (0x5000014000000100000000000000,0x2000000000000000000000000002092400004454404000400000000) :=
  ck 21 "SsOY1hcOfJlUnKdxVLktjlMrHFjxzGblKcmWw5xqlOymjMnlUsp5Yc3jTLKSyuFZyjxyblGyVsZ4xypHylXGvIw+wzVhzizgdneRzLLLFxkzY08ZpZUuLlbJlyZlmWZRo5uUy8jjGvIccqXLkx4qdKXDyvw42Fpx4zkxuTMmOTxYnirK5SzyY5WTKm3knMrKYszg/hymcWyxXJWDxluR0P8jkw+M0POKscYnxmWUc3hsjpLJuK2R+UZOY3lLNGjHwuWslkZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_147 : C (0x5000010040000100000000000000,0x2000000000000000000000000002092404004454400000000000000) :=
  ck 19 "0ycTxxwyXsY4tjS8idnDlZDNnLDlWeMcZY8uVPDmh1JyZnhyxxk8jR4qc41YrT5TFo5yLozXG5MssZWnFlGV9xiWU8mNuLSLpsjO5RXHGsbIuxnKnxieThx0sHl2UZZYjc5Ssdw2NxjYcsuM+SXKVYzjGxS4z+SnSeRnFcYblRtnB2U8Nnw2WNRmHFvi1Btwt4M8pOcjjH8pTWlMmx5MqxXLDjyWaZTHY8MeYrMa+MqVjTJrGuVxpmNRuSuWU8k2XjRbMmMXk8g9yaZlLOSuTeRsZw2ZJeR4Y55cWTWTTOFcbHFxn4wvJcTjnKZYtOXI5S4cbyOQ+LHKPjJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_148 : C (0x5000010000000104000000000000,0x2000000000000000000000000002092404044454400000000000000) :=
  ck 20 "ynKOyrGxWYdNHyqR2RnxpTjLiuKcjcYejkssa8pZ5Gwy8LPw4j2SeD41JxlqXkpyZyjxpnDsY5jTORpxqxl5MyvGMeG2UfGjYdjSfjB2yyR5lONFnyZlwvjRpjw5xWZGbE7yjRzi3kZZNxi5w8ZlOVfKiszkpZdi1k4ssWbijlkynKbKeLSx3I0+ScG8cOOLHOLLicvEa43Iyzkp1yMw7lMujJ+RtJsqmPE5mE9lLGyOXMeNDc5TLPIx2TZWHM5U8Zi1ktjcpS5Sk7MeNMy5PxkPhkr5MZN5LE08M2NxqYl4o/ImLfFjCs+NjT4yzGmNizCfxYbyllpZWJ8Vlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_149 : C (0x5000010000000140000000000000,0x2000000000000000000000000002092404044454404000000000000) :=
  ck 19 "LFxsxk45VcaOThzkdykeTS8Y2hjs8jYuFx4y3E5jSq5UpXHkcZY2fKWWWR5UyjyZTjUsl4c4c8k5pRbLkvGqlHjN5TLGY2YzE/DaZivDlleLRsnGTPHGQ7OxpMxnYrM8ZlPyMO40VzKGzcMtwc48WZHR+GxcmF3Dk5xWOeVQzY8O4zJyHzJjTJ/DOTOMLhfJ2LHGyXKlReRs8wxrjWHeGyPIfJTGbmQ8LfJjhnOU8kLtmU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_150 : C (0x5000010000000100000000000000,0x2000000000000000000000000002092404044454444000000000000) :=
  ck 20 "bKxXGnGbJcpGbisLHbibHJnlNHTHGspLM3ylZSysW4bhH8apnKGTws8nGOeJlsNnI5G+MnKNZS5cWOnyqLLmFtJ5HkzKcZrklcDuN8mhyzh4ti0HQ2uY+PExuY0yxnlVh0xmtisNw8PKmNhl8oejHJjfxKdjRsT5LhbpUTnhzGg9pylJ8TWy5SbRkbkbyrJYtHKXckXHi2xSp4uQ2Xg4uxpxj+I2xk5Y1xY41jWKx08g+NkssacbwdjYyniyTj8pKzFuNF/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_151 : C (0x405000000010000100000000000000,0x2000000000000000000000000002092410000454000000000000000) :=
  ck 19 "BRcbGM42NM3GWxkrM405Mp8h6VLZJ2MvEqlM5kvlJ5VHLKuKlVGm8dkxldFxpinNl5UcnKXKlXyZFxaqSy8rgvDypLik18aOPyWNk2U5HM402TGccsqrKeJxxbJD1mcizTlmOTDl+UxrGo8i8ZLOcPjHRWSvHMaLcq4ozmWPKnMso05HTi18Y5KT5Rsw8OUj+I2PGWK3GPE+DK6PP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_152 : C (0x400005000080010000100000000000000,0x2000000000000000000000000402092410000454000000000000000) :=
  ck 16 "Ssm8K6GY9kZ2SyylhtL8S5OJ5jJxsZjmMc03LxqVorjKU/I6VPIZxWVPJm40NOcY40mce5U43"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_153 : C (0x10000005000080010000100000000000000,0x2000000000000000000000400402092410000454000000000000000) :=
  ck 15 "EWxnGS5XGUtyZHk2Y2HEzPkaczyU5ZVHKuVSXnGKnKw4vg2WTN5HcZYccbOR0a5Q3GY5ymvJG42E3E5LuUNsjH5Q/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_154 : C (0x10005000080010000100000000000000,0x2000000000000000000010400402092410000454000000000000000) :=
  ck 15 "BLRWVckyp8aWjZPGOUsmLPkPHFjsw2TXkwy5y8mjwzoydjYxrGy4zJuUsbI07jGjizyZvGYyx440cN4rMXDyjXiNybKJ8m6HR0XP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_155 : C (0x85000080010000100000000000000,0x2000000000000000000010410402092410000454000000000000000) :=
  ck 11 "LHJxHmTHyORc5HYaPOCzsf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_156 : C (0x5000080010000100000000000000,0x2000000000000000000010410482092410000454000000000000000) :=
  ck 19 "dUxpS4zcmmS2HOZTJzHKbiycXxkcuVZPGmWhy2PDjaWMWsx4cWszBc5ivi0cWZyWHnkVjscvJpZjRbYrTJpOXKXEuUs5cY6TeSxbGTfEuNWSaWPOMzg4zyNuGzGVmljh8os54o2Pg8OM5ypaTjw468WYy4Y8s5HTlGnFppxp5HJ1GnFso6jNJsnPEHc8aWFeQvjfBy4kaeXhk5calZcqOV40qFc3GZktLhc8qh5wsnsrkcWcZD1ycYx40vKNlPi0WPJZLWXJZZZXGNHymTFuJZx40+KzI5WxcpR2yNsqaE8WfJTmYy2ND04xcjWyL4y8mVlkzf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_157 : C (0x85000000010000100000000000000,0x2000000000000000000000000402092490000454000000000000000) :=
  ck 17 "BktiWZyjPhlylnKfGjOMzirDZyXjMfEZj5aFPSeUNkeNyjqPC+FZXJnGOVh+I2xZnJJyx8M4fBnp8WNY2KeLGeGZPSbhsnJS0mfGpiuMcdyjmNnxjYzReWMWVZyM6VY1K+HKxL4bDsKnsnGRxrlScrJly8Uy4tlhnKjln8Rw85K4aeJsU8OU8pTjeG0ZxchjPOWNw4rjG+DxsZcaM8ZWdKOaSc4acbGm+MUx6cbI1bhPKi4Wc8Ni8jyNk5PFOYrJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_158 : C (0x2005000000010000100000000000000,0x2000000000000000000000000482092490000454000000000000000) :=
  ck 20 "BozxyqcOYs8WqMuRjbxllcapMpcmblLhnGyeFT1Jnhyk7Jg3i1JcqcaM/KjkybYtKh3xqPJYxs4rWNymTOScuSzYzUOzJrRvyMrmk5JjxO4xyWeUWxk5zHyQ+TkOcU+MZnkZcWxjeMsjXE5J2LMbuEvUQ+VRmvyNTjYOccRtLxjMqZ3kVtGVD5kZ40k8sZ+K0PGpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_159 : C (0x400005000002010000100000000000000,0x2000000000000000000000002482092490000454000000000000000) :=
  ck 16 "rGzHGypbGjMvDR4yjWxkvkpcivinE8ycZmPypJXaLcZTZVLFmxpmcWsq5HGZXIulPGbGeLKnKNxvGYseRtKT5UrNKR9lLKxY6f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_160 : C (0x10005000002010000100000000000000,0x2000000000000000000000402482092490000454000000000000000) :=
  ck 17 "BQeZh1PFTjZYZxuDuKypcppi/Gk5MzlVlMnZNjUxuU0sXRng9J4rMheNyUpMvKuRbPKpjk7yjjRWT5F4bQ6XDZnJjHhrhxsbjKZ8OSw3Jhubilyq8VOeJVXEujfKmHZMdC7MHlPE2KXYdwbZY+MozHw7jE8PGo5lf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_161 : C (0x5000002010000100000000000000,0x2000000000000000000000412482092490000454000000000000000) :=
  ck 19 "BLSh2yrGNsHmWUy4xy4zkaVjw3JnxpU42WVItjXGmPEublVGmTsHyZyfFZYbTMzjTMnxWJ05SsZzjcmOSuOLM5LHLJVzDTp4psbFs4yrGcqcOjj5StMTjZTWXJppfDjjjMsauWZMzG0spxVl5HJWZcVpyeSYtsk8p4sWspxmmnyWOWWTJrJcuJsnGw2TT5Kw6sp8YeWJ4jzK4HyxQ3yeMZw5yv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_162 : C (0x5000000010000100000000000000,0x2000000000000000000000002482092492000454000000000000000) :=
  ck 12 "nFxo8VlsNjylMnLllGsuwxmVeJnHjb"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_163 : C (0x5000080000000500000000000000,0x2000000000000000000000000002092410010454000000000000000) :=
  ck 18 "FFlcY8qHOHI7xcVmHMmeGljLcNOyNM58mYdG4tFsuRy3A+Gy4dDxMq6TxM458pZSzjKx4c5UdkuRsbOFw9JuGyycso5TylmVi14qM8PI+UsZpHOVLw2cjZfJmTS45i1LJng8zOUcZeRsPHKmNPGmZyjkrlZHyD6NPjRZk2XJZZcplxYzYdlSs5PhmkzZlXKmpYyfJqOVyTR2OU/B4ZVymysPksq40wbuSbGRXacaStjUluMnySdi3jMbGjcbgzZOXKjZyxpv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_164 : C (0x405000080000000100000000000000,0x2000000000000000000000000002092410010454400000000000000) :=
  ck 19 "0WxJ5OI8m4XJpNcWVirynixjo8mfKpmZHNGceMtw5jTyZHHlWMZyY+LKY0+VLDnDlMZfGONpONK8p8NS4ytLROky+VKyGvi0sZqZTxLZypmMqficXKqPDU40bGc5LPGmUjWyeRmcx40w8fJZDaxx4y4PyJ0j0fhnScOOHYz8G5jmWSlzGPlVE6lsYzOW2TGcW5UqlY02NxkucZouR05LLw1jnKqlZlPlJZOhtxqY5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_165 : C (0x10005000080000000100000000000000,0x2000000000000000000000000402092410010454400000000000000) :=
  ck 20 "qD1xmyWVTlQ5vJUdjYybhlcmTH5FsFncjsbFjReFc5MWmZ8NFeNMpZ8ZTOTNGpZxs+Dw5OSyfylUsy6LjQuH4seLSyeGwznFZcabkrULFbLkq2ThbG8RzF4ccuSnjKcnyWmHOeTDyaclaGuRrPGlHYyo85MvxaWhziZynkylzhxXkycVpbI5XJ4zJpmMeTPDZjjcamclmjHmUeTT8R2OS2NGxhm8maPibDWcmcmNlyXGh5JZPlF/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_166 : C (0x5000080000000100000000000000,0x2000000000000000000000010402092410010454400000000000000) :=
  ck 18 "Ew7JllMceLpRmXM5LK5UrJ8qmVlLovDosVvDaplNFY9jVMridw4XMrjMY08Y8muQ2jPGynjKwcsyeD1xjMeTcmaYdNxk/DkbJnOU04rKyspTOLMuUyWy5K3FpTcmVlM4zL4cp0ach45TMY8l3jFjmyY1jHw+UVlcporzKTjHxpY7EOdmTSxleNGsblcoPjlRnG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_167 : C (0x10005000000080000100000000000000,0x2000000000000000000000000002092490010454000000000000000) :=
  ck 20 "MNHovDplTG4mZ2UU5Nwe4WYdnKhsbFrKX4Zh43FsmHNlGx/I4jXhdjiOZXB2ZMuNOGcvDqLjM7kZnHGsLnjHHKrMOxyjSNvIeH8LHmMrLlVGyOONw2SzxnGZkqyxWfKppKw5XKcozitOTGuTTyNlz4xsMysfCrlPGYdsmORn4rMWXIrZypxmOOVhp0pXxi6G0b8NllGlynKWlXjRlymsmM7jLKcWdJZib5KllkeGxkuLxvB1LJT5LHOThWzGnyeDHlwzlWVf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_168 : C (0x405000000080000100000010000000,0x2000000000000000000000010002092490010454000000000000000) :=
  ck 15 "DFxph8OMxY/KmLOHZDxnKfKUqmbjSZWRcbyc5MbDfKTkbDxuKyZLPJeSyplcpjfFkzk5kxxZ5UrJuGV2VLSVhtf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_169 : C (0x405000000080000100000000000000,0x2000000000000000000000010002092490010454000000010000000) :=
  ck 19 "UsorcZNyjhzxiuY8OWZk1k8xllUypy5TlUbKPKOPkzK4WTxlyZLl8qS1g8caN4zScpsmXxllOVjozLkTrCy+cK5TSuS4bMcrkZynE8qMrOM4czR8NjjNlI74y1JpzDqNkyvGXEbhcnjO4XHMtDis3JOHbDFO/Koc5GsWXKpLkxs8o6M5HY+TKTcWo2cK7JVjWSz4mbGcJcu8jGxweXiyO5Kcxq4zGsabI6i2jzk2S0rKWw2HOyVPhHcbKcrJo0zsqUrlkZy5hzlLyheZkzLPkjxxZU5yhuM2LOI+NcllTw1luLHC3MaY2NFVyb4qdKS2cmTlM5kzf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_170 : C (0x400005000000080000100000000000000,0x2000000000000000000000010402092490010454000000000000000) :=
  ck 17 "zUZU3MmlU4jbFaTxqXyYi+Mc41xYy5YrLMbI/GVjQu4lkzcaivjJuJyxoLuKyvyTRsc5SsN5M0qqTinxsWplVWYrZcNmNZi+SsNymRrPKOXFkXsaU3DTHHix8qk4x/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_171 : C (0x5000000080000100000000000000,0x2000000000000000000000410402092490010454000000000000000) :=
  ck 18 "yxnCecaPI2YmsuMnTjRiePKrDPwPlOG2ZMrOTKcl4w58jieWGPkczDqNTjcpp5MmcnKOssbFWHaMU5sxpeKsyjeTHcY6UXk0j5NHPxljMuUycNjjxlnjRsZx0pkyt4dKOwy8mWViy0zJ4qlxs5PFoo16MaxbjTDcTvB5LOWUOnk2Kcnhlxj+UY08G7GpiZcrPKU2Sax5UpukxUm8vKOVWYxyH2SH/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_172 : C (0x405000000002000100000000000000,0x2000000000000000000000000002092490090454000000000000000) :=
  ck 19 "KWnGPLGjlozGyjqPK4ccxuGs3JpY4rjGzGaVLleVkcrcFblS5lGtRxLx4o2VcMy4bZNyWYseRszjQ43NLxOGzhrOKyY1zisLlrKxmy/KWaUyWcspYtcVHpG5cOVj5KzGlxkzjS8Jjcmy5Lkcsqsk7yM2Qc+XwJ2eNMcF9Dk2eQeSbsmTHyWi0443GCt/DQ2XQ+NRj5Rspw3KZmZsHnKYse5KOPJWypU5Sbcka42VVlKxdPErHix48ZZVO5RWzMcOyJuf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_173 : C (0x85000000002000100000000000000,0x2000000000000000000000000402092490090454000000000000000) :=
  ck 19 "RsWZLTw2NxNiPHZVFcnJldKMs9ZUZxk5cZWLWD+NLMyaOyU6GxxuPxh6Y1lLTjMuUHrlRrk1Q2co+ROxjHjxpSbY2MOvDjFtnhTjPKxrJOS1jOwbLlxofxi5RmTxnlJs4pw2eNKsNYcrnHKLO5VKZSN7GZZVjLjxoyll3OJljw6TMeXDKluMfPKUuJ5RlMc8eHMmbK5Q8OZwnZ5MZbDllPC1k2Nyk+LGcrMh5cOTmLxY6Syfi1MxlWnGjjkm3IfKml5GjxZw5w6Q8bpDnyTv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_174 : C (0x5000000002000100000000000000,0x2000000000000000000000000482092490090454000000000000000) :=
  ck 18 "LGxZnKqoq2Kyp0Zmy8ahsnOVDtitymMcWeTGx5UsalZNOVN5UppsqU5S3GLYzRmNxpPkydPJmNOTUZaXKnxp8mjHHhxrGPGZLjyZk+JzKcuM0Wcxp5SsxyXKPMNmTPGSz5TLSZsbJyWMpctjxpiuWbGm8VWVKuUYsvklymNJfGGteMbG4o7GeUbKY3GNcZksHnhbyjYzMzxjZjYqZLcuUaKz8MN6eVQ8qOcVnDcmHkyfKxjR6Mzj4NynHFZPKwzyLkdLjGmZsZeRx3Ko4yqV8Ljkxa8Tpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_175 : C (0x10005000000000000100000000000000,0x2000000000000000000000000002092490092454000000000000000) :=
  ck 20 "ZHyXKcjUjonT5FZdjTGZlybh0NxYc4zOM08GO2VTLyTYmo54cObGOZ+MlxYryWZws5OV8KXC+WUsozyjeM0XDTLRnjlS08oy6GYuct5RlsOaNTxTnixzJso1kx8Y8k42TZZSnjPKhlXlHYcz41QslrzC2fBpxj4sZXkVuQ3F40szLFOML42SvFUPHOU+HLSxo6Vk8p5GOsbFaXw5Up0cmnlI3FWNZXjRk0+HJpyWspqXlQ7MWNcWU5LRzJnTlJpjy8mmTMZybkdMvixmTJnMeRmjPJjY3Y3ipMa3KZVinkvIzYxTuWUs3jE3ErY00xblyWVxmmJ40Z/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_176 : C (0x405000000000000100000010000000,0x2000000000000000000000010002092490092454000000000000000) :=
  ck 14 "3HIzxOHM8koyn5PEyY2XOUzHKHzlDcjvGY1nIdJOWeTKWcnOTKmZPJkuY8WPJ40wzv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_177 : C (0x405000000000000100000000000000,0x2000000000000000000000010002092490092454000000010000000) :=
  ck 21 "JnLGXMYyOH2ykzOY5C2Zyc5ZMsVnHxWaNHFPKo8qPiycWw2cxjTOY8ZjJzGuVym41MajYeyVzw2RuWUNjTjzwtisV3JmTlYxk46MzxlsmcZyHOuTSbFaxnFsZeRnHKzOUK8slsyWZHNG5LLSVljjyWVjbjNxjljStlYtPiy0jjU5lOLS5Uw9yNpxnjRmYs8kyy4/KHhcxkfisOylsWjRuU8TmeMzitDjspjlxqY2MzPGOTZ4XGyxpXJZso5TlMWxj5RtxqNJ5YxxnFeSt40k5xZnJcqMfGZY3KNixlxynnyU4V4rKM5MbPjRykbh9ixbF4w7KuUzKHLLxkZ2PGZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_178 : C (0x400005000000000000100000000000000,0x2000000000000000000000010402092490092454000000000000000) :=
  ck 17 "BJmS8Jscx8qsjSnZUroxsZycvKWM4x4x40pWNJ8bwyzlI1sk541TG40TlHzlRaclaNM5Gxqc4s8mmWM1eSpsmWWHOcLbJZSyrpLw5jNON40bFJxm5saZnKV8J5Yp4Y+Mk4XWVsWj4snKNnlHKpWPKZckuXE2U5eK0lTjGbk2M/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_179 : C (0x5000000000000100000000000000,0x2000000000000000000000410402092490092454000000000000000) :=
  ck 17 "zKrLJw6LlMZybh2GyjZktyfGR5K046SnJprGuTTGXJvInYzKeR0yyZbJloyxnhls8mpS5NmSy43JY5eVLMyPLhZnFS6OXGxpGyVuUtymlM5NjG/I6NlTI08jHjWmcYbjZjXix0sM0mnji4jlxkr+NTGrBblJuMw3DxjTuUzjT5THKxomzk8OjZxakdSdymZWi5TGlzSsTnlMZp+MyxPI2PKZYzJp2VMsWOV4ssyw6WN5VGZ0ZjPDYbKtj5TLxllOUx2VGyTZxqM5H4dJsxmLyNOH4cmnjLKTPJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed0 : ClosedState 218 (red0, blue0) :=
(br 62 (br 94 (br 76 s0_0 (br 84 s0_1 (br 77 (br 90 s0_2 s0_3) (br 74 s0_4 (br 81 s0_5 s0_6))))) (br 100 (br 88 s0_7 (br 84 s0_8 s0_9)) (br 88 (br 58 s0_10 (br 74 s0_11 (br 90 s0_12 (br 122 s0_13 (br 130 (br 34 s0_14 s0_15) (br 138 s0_16 s0_17)))))) (br 76 s0_18 (br 91 (br 124 s0_19 (br 118 s0_20 (br 136 s0_21 (br 130 s0_22 s0_23)))) (br 79 (br 118 s0_24 s0_25) s0_26)))))) (br 64 (br 70 (br 92 s0_27 s0_28) (br 74 (br 122 s0_29 (br 102 s0_30 (br 132 s0_31 (br 52 s0_32 (br 42 s0_33 s0_34))))) (br 76 s0_35 (br 94 (br 77 s0_36 s0_37) (br 100 s0_38 (br 88 (br 50 s0_39 (br 58 s0_40 s0_41)) (br 91 (br 124 s0_42 (br 136 s0_43 (br 130 s0_44 (br 148 s0_45 s0_46)))) (br 73 s0_47 (br 79 (br 124 s0_48 (br 118 s0_49 s0_50)) (br 124 s0_51 (br 118 s0_52 (br 130 s0_53 s0_54)))))))))))) (br 66 (br 94 (br 92 s0_55 (br 72 s0_56 (br 52 s0_57 (br 32 (br 107 s0_58 s0_59) (br 42 s0_60 s0_61))))) (br 100 (br 84 s0_62 (br 74 s0_63 (br 54 s0_64 (br 114 s0_65 s0_66)))) (br 70 s0_67 (br 91 (br 58 s0_68 s0_69) (br 79 s0_70 (br 73 s0_71 s0_72)))))) (br 70 (br 92 (br 94 s0_73 (br 88 s0_74 (br 118 s0_75 s0_76))) (br 102 (br 88 s0_77 s0_78) (br 72 s0_79 (br 52 s0_80 (br 122 s0_81 (br 132 s0_82 (br 142 (br 114 s0_83 s0_84) (br 12 (br 162 s0_85 s0_86) (br 152 s0_87 (br 162 (br 107 s0_88 (br 117 s0_89 s0_90)) s0_91)))))))))) (br 94 (br 74 (br 72 s0_92 (br 52 s0_93 (br 32 (br 152 s0_94 s0_95) (br 42 (br 152 s0_96 (br 172 s0_97 s0_98)) (br 12 s0_99 s0_100))))) (br 72 (br 58 s0_101 (br 42 (br 52 s0_102 (br 16 s0_103 s0_104)) (br 26 s0_105 s0_106))) (br 76 (br 52 s0_107 (br 142 s0_108 s0_109)) (br 68 (br 77 s0_110 s0_111) (br 84 (br 73 s0_112 (br 71 s0_113 (br 69 s0_114 s0_115))) (br 86 (br 73 s0_116 s0_117) s0_118)))))) (br 100 (br 74 (br 88 s0_119 (br 86 s0_120 (br 85 s0_121 s0_122))) (br 58 (br 72 s0_123 s0_124) (br 50 (br 76 s0_125 (br 68 s0_126 (br 72 s0_127 s0_128))) (br 54 (br 98 s0_129 (br 114 s0_130 (br 122 s0_131 s0_132))) (br 98 s0_133 (br 86 (br 42 s0_134 s0_135) s0_136)))))) (br 88 (br 74 (br 96 s0_137 (br 93 s0_138 (br 95 s0_139 s0_140))) (br 58 (br 69 s0_141 (br 71 s0_142 s0_143)) (br 86 (br 50 s0_144 (br 34 s0_145 s0_146)) (br 78 s0_147 (br 50 s0_148 (br 54 s0_149 s0_150)))))) (br 76 (br 118 s0_151 (br 91 (br 130 s0_152 (br 136 s0_153 (br 124 s0_154 (br 115 s0_155 s0_156)))) (br 115 s0_157 (br 121 s0_158 (br 85 (br 130 s0_159 (br 124 s0_160 s0_161)) s0_162))))) (br 91 (br 58 s0_163 (br 118 s0_164 (br 124 s0_165 s0_166))) (br 79 (br 124 s0_167 (br 118 (br 28 s0_168 s0_169) (br 130 s0_170 s0_171))) (br 73 (br 118 s0_172 (br 115 s0_173 s0_174)) (br 124 s0_175 (br 118 (br 28 s0_176 s0_177) (br 130 s0_178 s0_179))))))))))))))

private theorem goal0 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed0 c hn
  · intro x hx hb
    have he := redFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption

def red1 : Nat := 0x5000000000001000000000000000

private theorem redFacts1 : ∀ x : Fin 218, Bit red1 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 60 := by
  dsimp only [Bit]
  decide +kernel

def blue1 : Nat := 0x2000000000000000000000000002082000000000500000000000000

private theorem blueFacts1 : ∀ x : Fin 218, Bit blue1 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_0 : C (0x1005000400000041000000000000000,0x2000000000000000000000000002082000000000500000000000000) :=
  ck 16 "BMZxWTGnRrJjlcWWvGFbhmyOspU5XjMrYxZk8j8kscuTMx5TRTjcaO5NMWxWS8rjRpk8WOUrk8WTvKis5hyyg9ycpo54w8ONxlmNXiah48rwsbkcj5Q5PGcuGcZsqbJlxlXkzMN5I4a8PI2NuKXKUrPLFWYtjPDZk2VwzZXGZRqXv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_1 : C (0x5000400000051000000000000000,0x2000000000000000000000001002082000000000500000000000000) :=
  ck 19 "BFiuSXWTHM40c8Wkukw8yTkw2d4nHGwnJ8O40bLJxPhsplPGsjZTsR3kss8U5WS2I2NcUXl4ycJ5zyHZSzOGcrGJ+FcHS5jNyqaeUOdGcLjY1ZxOOTk8aY4z8ah4WyyXFF+GsYzw6f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_2 : C (0x5100400000041000000000000000,0x2000000000000000000000001002082000000010500000000000000) :=
  ck 17 "C1MZR4yXDo2M4dy5HB8byUrR6OG5Rmx0mStybjhsOfI0XOLjDeRx5GyO4yUdnhxlvGNicWZylY+E8VPYdP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_3 : C (0x5001400000041000000000000000,0x2000000000000000000000001002182000000010500000000000000) :=
  ck 17 "JsjccY5Lh5cRqcblRjy8NjcVOcojeLG4sZnHyFZcrZLySzYbGNNx4x41I5PGLj4lxTvJMXMuFVjXGNyK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_4 : C (0x10000005000400000041000010000000000,0x2000000000000000000000001002183000000010500000000000000) :=
  ck 18 "EcpjjMuNhfJlHhaOpyY2XhnJlPGk8bjKyYt8aY4yNyWXjTGY7xmNlOMsZXHw6YsylbM5Q8NPhv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_5 : C (0x10000005000400000041001000000000000,0x2000000000000000000000001002183000000010500010000000000) :=
  ck 11 "UPGlNyTjJ4mV8K4cZ8k3JpLhtSLuRnJrP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_6 : C (0x10000005000400000041000000000000000,0x2000000000000000000000001002183000000010501010000000000) :=
  ck 18 "BNMw5jHKU3lHJsl4rSyjxkfyNixk+HLJhn40xmg9w41HjcNmZ8Zlg9JpTPFFXhw/jhc8pZRtZTNG4Nni0Y8jxk8eVIfJsyi/JZJl0Zjj4ysjjeB8Zw5S54sbJ3JORxeM2UdkmTxbJVuQZ8bI6l5GxtGi15Usaxo5LpMnPJZNYzYc5K5RsWbyZOHHY4uNHSfJjS0ayuNLLOHULp+UxrMqkrnGZksbjRXJ40cxWNdyZVMlL6MzjMpxmcvKVh02Gy4bM8mU1LFZW5LjNJcYz+KWcycWdKZOSjPynFTk6TeHJsWPFZaJq8NlXGOTLJnjJfDjlOTKbOM08aTo0cuLKw48/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_7 : C (0x5000400000041001000000000000,0x2000000000000000000010001002183000000010500000000000000) :=
  ck 18 "xsotbJZM6lI2TdYycpTtYtw41YzjPJJ7FqHlWFzRZvKWOMy8itkzOMyyZcZHSXPjTMxqcZoz5Q2cOuX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_8 : C (0x5000400000041000000000000000,0x2000000000000000000010001002183000000010501000000000000) :=
  ck 20 "BSpyWcZpYsuRydkacZvGVOZMnLkvKhzGblNLJmyquHJy5Ds0uLE3KbcmYxnxHK42LQ5eWRmk80Nh1yLONjcmeLTKZNyZclNh047JqV4cVjTFePGlZyoXOJrxo2LOZPk0S2cZsO5LQ2U5jPKjijxeyjZbJpLWidGzksuNPDZmOYbOZxaVONyYzjXxkPGuZUdFcZZmNJ5XFuUxhzkdyG5U8ZeRmcmnlJpsymB3Gw9E5R+NQunijnDNjbK8jS5LOLJuMbMOc4qU5yp5yGy6LFuOLB8VjcqXkycU6OTybsHmhzHjZScxpmcm/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_9 : C (0x5010000000041000000000000000,0x2000000000000000000000000002082400000000500000000000000) :=
  ck 18 "BVGPKWyypllTGsW2XKhuZUaWdyaxmZG6TYsceGyyH5TM4zBvDjS5D8lqLkc43yZYN05Yc0NHnGmUbGd4tRVsbF4nGw2xpdGY5fDWHScPkackfHiw7DPJqlbwrZiM2Y9CObPDleHFlwa3hnLJjmjPGY2WfGHjNjS0pnGcaU+NNFyjyWFcW5LHycpmU2ZXknLGv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_10 : C (0x405000000000041000000000000000,0x2000000000000000000000000002092400000000500000000000000) :=
  ck 18 "RZR4xlfIzk1sinpD08lo6Uxl5cVobKxuMyssVpTLxLlJyxOcpk14tSzHyMpV05HHHxjRuNWJql5UWVk+SyxsYzyvwyuTSythLjTDnMO5Mlk7JTyV5cOh8jMzOSzDpybhqTX8OSjx4Y04XcjZTjlMyqfGTOeMozzJl4zNFcWWUbxWY/Dho+DxxOc4xsWco7hsZ5MOY0jnyR45Twy4h8l+RZdGcLw2llDtHxkng3wdg/Fpj4Zk8rKUauPGysocx+GplI/KNYeNjcqDdlk+Syw6jsVmHorG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_11 : C (0x10005000000400041000000000000000,0x2000000000000000000000000402092400000000500000000000000) :=
  ck 20 "E44zWzDHpTjlR2S8Y1jDazjMuHGuTJxZjvJjNZRdyTh0eGjw5ywusaUzlXJamM2lTwc5nKOk2NhsfjSpsm0qcbFjk2T5SQrbyyTO8aVlZTi42Mq4W2LSc0lmLceU0vIcZTHl5TFnSwebw5ZRs4jxZnkyynKk2XKZWjVi08jmNjH5TRnGZbJZOKnLJpy8WYzlNimy3klsanLSZZMcZ43KFc+NMjpyaNPLI2LYpc8pZUsbPGMxeYy4xuSzZTGc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_12 : C (0x85000000400041000000000000000,0x2000000000000000000000010402092400000000500000000000000) :=
  ck 20 "DUpplyclaZTOGPGZHPGOl5LGyOE/FWaaTLWKpzyaXixsmeLJONhblis8qYcjbh2xOTH8lYnjF8TijyuKcyi5ZTjXh0mZO5GHlcuVMZcxlHjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_13 : C (0x5000000400041000000000000000,0x2000000000000000000000010482092400000000500000000000000) :=
  ck 20 "BG4q2VRsZ5SmPxpUpy5SbHKeGxPEW5LlxpH8TmUtlR8jkmN6TZGXQx+UcPD4PMcWaNk+LGyaZHjkzHweGceS8Z8qSPksqXkpWyzHlkpWWVzHkyymTcmUnlksXyuSx0PMaXGeGjWclxpTcVOI9xkeRvBseS24cy0rMmcZk5MtLkrLZMnyMx4zONF8ZHjK0Z7GVhuMOznkwXOYtTyY4k8nKjPixjLZcvI2MuSN3Gi5WRLtJXZWVFbD3yVLis4q5TSpjZPJlHjsi5xmeRsdMnKpyOkXjcZYtjM4tXlMyjxcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_14 : C (0x85000000000041000000000000000,0x2000000000000000000000000402092400400000500000000000000) :=
  ck 18 "DTJosuXJkzTlMxk8nLkbJyXxhy4zMcXjS4mxs8llZJVpeB9WHcakrTLSnlRcnKWcU6OVU+SxXNFjNjK7kdFyWvDlmZWFtlDHpjPlM0sVnDsaWVTjTyk2WNY0nXg8PGYm0rzOMnKpk/DD4PKo1jYuTelDLnI2eMajOdHw6VlE6PI4tyM3kyZ0nlFxpWZ2HGYc8jcOjyKy7Ex8OTGdLyTMZeVJ4fjQnOxrJyTZMm/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_15 : C (0x400005000080000041000000000000000,0x2000000000000000000000000482092400400000500000000000000) :=
  ck 15 "EaZycxozwuR8NFyeUPjHGNyqLZO8YzE2ymjk3JPLlK1E5cppbFlLyY4uPyNSY5xrjYZtKTy8Scx4x1kcT05HWR4pcbhngvX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_16 : C (0x10005000080000041000000000000000,0x2000000000000000000000400482092400400000500000000000000) :=
  ck 19 "MbJnGWZw5xOlNjPKTFpzjHHKm5Mjx4jw8o3Gnw6TknOVR0PDlnDaeKZyXGeVLJPFT4ybHDnxpVTMq5It5Gx8Zk5aZK1Q6ozj4zJPRTmN4nSVscmVpH4zGxJ8TK8jHaeFxifKfGKcoc7Gjo3KeMseTJ0rjLPFqKXLMHl5HLh2MzDPKinY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_17 : C (0x5000080000041000000000000000,0x2000000000000000000000410482092400400000500000000000000) :=
  ck 18 "DjmytE5OTHsslpOU5ZiZyc5NFnPGZPKVYy5mMxnKuRcxx8YdHitkyeQ5xXkx0Y2cajSZ4dkOxcbw02ZjJx5G2Q9eUxs1GxpZlcHa8qM0nk4WXDnZRco5h7JpxuDysWZTwuTbKU5GxXLlRzOHGjWH+UmqY1UXkyjxW/FSbG4bkzONGD8pOjeNGVOLPKuLJyXlTONMOcWUW4c1ZLMU5xvJjTjcqZnjDo8mlWU0bKryZYzMnw2YzuStSrKrIuRXo8lrDmZHZv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_18 : C (0x5000000000041000000000000000,0x2000000000000000000000000482092480400000500000000000000) :=
  ck 16 "Gw2cGzjWxmYeOS3KpOM8TKmbjFpyY2Nk2xmK2MrONkZ+DZxmTyZ4xHyxGeVlceMzMbHKZjWRvKUxuM8qI8vIeSyYteTMcOj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_19 : C (0x5010000000101000000000000000,0x2000000000000000000000000002082000000040500000000000000) :=
  ck 18 "CTK5RuMxzFcvGGUr4zkyORzw8OWHPirJzRVlZjPI43jMqZPGnlMHyk/Fmkpw8sYrxmjw2WM4z5GRfg8alsp4zMo8S5MuTSnMfLK8ZZRjyLGusm4zHOVMbhmxyyNR4c/E5E48Wi+Jpcsaw+NKp4xybHG5TMmHnMaVjcWOM2M8ZVlmUsqo/CnG5mG2UZbHyorHh5TlixsYfiOcsZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_20 : C (0x5000400000101000000000000000,0x2000000000000000000000000002092000000040500000000000000) :=
  ck 20 "MOKcfJuUjpw7KmOV4ywnHZ4allMx40zxY0c8Njkul8mmMeWUeVZLOVRxxrichuO4xincqxpOZ8NI5nMllnFhtkuNlSTnleMbGO4WyfEnMqWycYczyg/DbkY3HjSZfFMyZllkzK8aOTybFOHYs8YyxnHlMd05RyjjlZUxnK4zxjllLZcpXDJy5WWUaXGfGY1leHRsqnKcplZcmOONGyeTHG8mZjzjJ0NsM4y1yQ/kXGU4ybLw4dUeYa0a8S4djDeUxxryJWdDm4dw4y4NxjVsdlSseTMpo6Nl/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_21 : C (0x10000005000000400101000000000000000,0x2000000000000000000000000002092400000040500000000000000) :=
  ck 17 "EzGlyVnDpPGYdieNJxll5Sx5HJHlxWmVT8icjzjYmy5HKnGpMyp6HT5HSbGqHWSnxsWU5M0+KdMmjjyjOVZQ5z8qk45NinYcnHizMsPMpaUpy5SbjxnDZNhfjTKcpY5cOsyeVUylyOkziXcTSuU5Zcqk2Kyq5KrLfGjR4nGynFbDmM6XlKxY8lh7jJi8lmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_22 : C (0x5000000400101000000000000000,0x2000000000000000000010000002092400000040500000000000000) :=
  ck 21 "BqlyLlNsmaU0ryTOkj5ZUcTnOVIryYTtsktsWNjTPGlZG05XKNYxt8DdMG2OitYwz3GQ6XxOT4tJyZWw0d5KsSeRw/JbBfi0bJnMOV8qNpTSjdk0ypTjXFY48NlC74Nylck/FjSrlMWOVPjI84bNLGF7Ki6KqVyeGcx4sPF5PA1yx5HKa5Mfgbsa4cjybJVlHoya5DLl8Kk3xmOMbG+UaLS5JyfJWZyTOTJy41xLLZSuM2TONK05NxqVZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_23 : C (0x5000000000101000000000000000,0x2000000000000000000000000002092400400040500000000000000) :=
  ck 18 "FFPI1yTOU5xlicZnwy4tZSbyZmQo9kZyZfGrJmTbxpSozjnHR4uLKsK6Gj+Gsw6UvHxOWUcj5Rl4cVnkdRjVOcWPlSNnNGS48mI2xo5Pi/JHjZUNljXhp4zSmyM0zlVKPyYdNkcp5cllXlLG0aykzxTZSuM5Zkm3KbishWzl3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_24 : C (0x5000000040401000000000000000,0x2000000000000000000000000002082000000140500000000000000) :=
  ck 18 "MxD7GGecmWHOTD5LQ7Jbw6S5huKNVmyVmxbiWXcpmRzLGp4ypXks48aOYtGzjZho3jZLGsuP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_25 : C (0x5000100400401000000000000000,0x2000000000000000000000000002082000040140500000000000000) :=
  ck 16 "zHKlY1caY1hjdE6RuPjJbMqUrxaXGifkdKsZPGxvGZDzZRbKXxqRjllxleVIyn4bG8aTGeMTLnGeDzjMsf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_26 : C (0x5000100000401000000000000000,0x2000000000000000000000000002082000440140500000000000000) :=
  ck 21 "BTMaOVTyo1jF8pSzlTFjZS3KfFZNhlycuMqc5XGGzjGcj4ZybLGxjXJuInxuUxcmjmTcpNyRxs5ht5UdGcrjGjlypNjsLZlZPKjmfDJeaSzLiF45crJknuQ5zlMxqL4zGMq4q3GlLjclOKPw04suMZxvCsasWebGWZXg8qWZY7Icth4zxHjjPjSslNg+XKVlpLylZyTvBnG2GtizTknTFmxbJbhnI5VlXGVcWlHnjJhtPFOZw6TGuXKkx5WNVEyuYveSZjKy2LspNsMZuMnR8LqFZ2TMZjzlG+HMLylDzjjyF4nFtifItlknHkx/Dkx6VTUO4ncOZjSxK55VKf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_27 : C (0x5040000000401000000000000000,0x2000000000000000000000000002082100040140500000000000000) :=
  ck 16 "NRHjcaQ+DnFyMl58pos4y5TI4fDjocy+Dj8lBum4w2M8PkpcqR3Ec43wycY6xS5OVlcmZXkOJxnYNvOMOsyUlpy43EW1OU8k+GbGxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_28 : C (0x5004000400401000000000000000,0x20000000000000000000000000020c2100040140500000000000000) :=
  ck 12 "BUllsaWLRs8jjVySeFxpN4tizPGjZG40slZWR+Scjmcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_29 : C (0x5000000400401000000000000000,0x20000000000000000000000000020c6100040140500000000000000) :=
  ck 20 "BrE8lldIdMN4yx5TlHFsHnhjweTPjFllPE8OnGjyo2SangvHGmn5KcaysZahl4ycZXknPFaMp+LRxpRod8TnKOTHjyOOkaPNjHLHht4ysZlw2Ysb8WkN5OScYvGcqo1wm5yY0ot5w2ljlWRsWZzyVWFzLjMreUssHbY0PGxSdica2fGTScO6QeZXimVlnk1B3GNjozlSrcqOJ1ZcaY2ZN4PKcMynjxWpUn5JxcyOlZHXGTOLcko83iPRY2VckzZPKNasVR4zw05HlNGn8UPg48uDziQ4/MNJrj4Wh0bxZjw4Y8Pc5HTGjRbcsWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_30 : C (0x5004000000401000000000000000,0x20000000000000000000000000020c2100440140500000000000000) :=
  ck 14 "0mbEtjY8YzlHONnGqU2NlThlylkzw42cJ+DsjnI1Pyo5WMXJT5TDZymi3JaY2c4lzcjh4D+VkPlFsZyqLT4XX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_31 : C (0x5000000004401000000000000000,0x20000000000000000000000000020c6100440140500000000000000) :=
  ck 15 "EyHsmk5Nyh5DPcZWNFll4yeDuGclyZST8YsynPFmLfGkdlMOuFzLKHsY08WpOL5MhfI5fJkzjF4jnKxVlcjHk6LN5FnSZTlcxrhaKbxhzw42UxflQacaeHJryVh2McXyZMcZ4xnk441cHpZZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_32 : C (0x4005000000000401000000000000000,0x20000000000000000000000000020c6100444140500000000000000) :=
  ck 16 "GyxVsULuNM5Jtk2HE8NYvFrJjWXknKOUzHbJozk5bGTjPI43xmky2Q7LDZXinDxmNj4bLNOGzRv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_33 : C (0x45000000000401000000000000000,0x20000000000000000000000040020c6100444140500000000000000) :=
  ck 19 "BI7SrGTisxobOM8aOZNTyHZLlU3w2ThsM8Wm4qypLpMi+V8ZLOGPjwa2HOU4dTVOD3Di4yjOPFjiVblG8HlZGy85UrI2MlycpuVS5Gt4qTbMHo3xaOS0zGPI25GjcWcw2Vlw4c2cOMyeTPFpjWNckynlJlyuRr4i3B4k86MdHMfJZkvGVGy5njGscrGOywzng3I5Ds5w7izJMumylKccXyo048v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_34 : C (0x40000005000000000401000000000000000,0x20000000000000000000000040420c6100444140500000000000000) :=
  ck 20 "DNNSaM3FZg7lNkMfGeVXKWlKnPKZI2cuUriOPGOyXRspSubFaOVx8jOHYdKvGOTinMtwyzmMnJuQ5rEblpylOS3kxjZMzkeM8U1hzcaNcjZ4U6TPJOVyNmyTnwelUxypo+M0WLPGuNRjsNHGuY3Jq5NDYs5NJOcaNy8TjlLLI0uWVyZbjSTxXjGp2U1Djs+MxlymbJyRto3DmfFjY0bjB8NjyH5SzE3RpD8j4xsZTkc40uchzjGzv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_35 : C (0x5000000000401000000000000000,0x20000000000000000000400040420c6100444140500000000000000) :=
  ck 21 "BVzGlhTRn5cOhNx8Yyrk5RVjPMmN4pnMM0cvGrKGxnuVSY8hWcuLLj5LKcZmWWNcOVM3IduRxnJcpka4403KjypZK4zpGYzzG5KcZPJ5MnxWTlw5Kx5GcpyZDtOUucOXkw3MZbGWeJ0ZX4rGPDY40xxj8pTgPyjcOHuM0bPJpKpzjHHlRzLOMOzOKzyaUayymxmeMuMXJXJT8aR41jlLMVLhulXJWeNJuGpjyd8WlNOTJisrlPKYmY3yOGR8b4yXDWYpxjfBkezH40sLpylZicbKeJybPGwNnpwblWWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_36 : C (0x105000400004001000000000000000,0x2000000000000000000000000002082000000540500000000000000) :=
  ck 15 "LUsZybGONZMpNxehso2U3GOfJplUmTlx5bCbmY5Gy5YsvDh4zG2UdHjKPcaWDcK+SZnI5eDZxjM8f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_37 : C (0x5000404004001000000000000000,0x2000000000000000000000000102082000000540500000000000000) :=
  ck 16 "BDqjcqpkyxG7lRcHZyOZHZfJOh4NjyY5fDoysxm5LFbkOKsaO88jo2WRxlseVE7iycS5ll4nOTMWxyjZ8mTlKNzJmeVKVxylmcpL4tQ8jWXFspeUbMayU8lLJ5fGmg+WTJ4xZZHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_38 : C (0x10000005000400004001000000000000000,0x2000000000000000000000000102082004000540500000000000000) :=
  ck 20 "JzJyyPGknMuHWNcmZTcqmaUOXi0mS7ONVxhzOkdTg5nWHZLRzOcotTJ2DdJpeUrKybG4yx8mWS5YxqZOXMuTMqmxOcWpS5jS/GZkzZKp0XE7LkVqczI0ystZl5RNTyjZM8VidjS+SymspNlxpLmXxjZjYtNOHSll4nUzDjnLD5NNYzKtKV8Y4zLjTZFy45M0YuysMubB6eM0OylyeJsxwtll0ZsGysXipymeSy/CytlMnizJzibGWlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_39 : C (0x5000400004001000000000000000,0x2000000000000000000010000102082004000540500000000000000) :=
  ck 18 "TMahvJHi0kbsm4zyOOHHPIzlHYczlRzLkZyjLw2XLjUbGyG5zjM4xxyck2WWNKxrxo+TMbI2XDpMeOLE8rxp8UZcWziTxyOcmceTKxlLuUacmxuLJlWzGLOXJqZWTxofhmx0WVZi0WeU0+NMZPhrSaconK8mY8WlG2cW8SmXGrLjQ3Gp5Msc5JjlHwW2UfJTjci5leTHKNjPJjyqjcmkxueHKSx4fJyo45v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_40 : C (0x5000400401001000000000000000,0x2000000000000000000000000002082000004540500000000000000) :=
  ck 16 "UlyToy8kzjM5MeVjMpy4dymZjizHlNDeHLDZs8akzGqXK4xxlxnlJ1HFl8bFkzilybFlPKMzja5GXizDx8THJymm5HYx4ykbi3JjeVJxf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_41 : C (0x5004400001001000000000000000,0x2000000000000000000000000002082000404540500000000000000) :=
  ck 12 "DRsZLBz2GzyaS4zlTkOWLLJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_42 : C (0x5000400001001000000000000000,0x2000000000000000000000000002086000404540500000000000000) :=
  ck 21 "CzMsqcpM43GVpHcaNjpVG5OVGcblcWUbicvJpkXjNjHFnmUlmR2MzLhsZTyyZymWnlLKnwzpLyVkZxnxlMp+RN0jpcNPJxLMtKuTkm8mLOXJoVmeU1hzHGVZ+JWdHDsyaTY/I2VjRmMfkxS5I3Jbw8loz4dHhLZkzzGY5UlZyZ5TcZk4ZXKeLG5Sm+TNGsnKpZG4dLKeVVHHxkznJGmNOM3JpcVritJ8pZjTScZx5w0PilnG4cOmPG2FbLGT+TGslJ8mY4xuM/E05OUm1kWcsxllxmyVmWLjyHnGqVZjU2T4gfxcONNlL4xZDvGnGRc4ynyOh7haxHY8otZiy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_43 : C (0x5004400010001000000000000000,0x2000000000000000000000000002082000005540500000000000000) :=
  ck 16 "V7GkYZ3B2ZXlMzimZsnhyY8tlHJLw4Z8Z40ZXB8Y8jWY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_44 : C (0x5000400410001000000000000000,0x2000000000000000000000000002086000005540500000000000000) :=
  ck 22 "xrSabJZNjZsR7jMnScuKthrQ/EccmV4040aTZVVaKsT8VLk0fJWNx5SaxUyWZ4tKpflD8GPOTFmL3Iym5JuNHGeHMzDjcabGj4yf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_45 : C (0x5000400010001000000000000000,0x2000000000000000000000000002086000405540500000000000000) :=
  ck 22 "HHScjspR45DyjynONJVi3IyPLF4xyV/DaapZNHkxVuVUsWuRx0xXHk1MqyPKReZNZF1yhsLbJeKdSfKZjS2Q3OU15U0ypnGZOR8mU5M5MVy5RvFYl4tkGzXB2jXJn5RZlcbA9jXGh1yllk4d8mYrK4djJseQ8dFbGYPxpNo8mnlDqVlLylclw6F55TI4fJnGisPjUvJYPIz5KtGTSvGxlVi8X8ZheUzMnMeLHLKOGyeGcueKbGNp4ppcJnks8almMOW44fIjx44W/DpHkK+SzisaOHmXGZyRjOS8Z48aNjh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_46 : C (0x5000400400011000000000000000,0x2000000000000000000000000002082000015540500000000000000) :=
  ck 12 "THLKw5cis8mF1yHR4uZNGM4zJ8YuK/GMqXOWTDw7KOp40f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_47 : C (0x1005000400400001000000000000000,0x2000000000000000000000000002082000015550500000000000000) :=
  ck 17 "TFcOcmsnKOKx5HHRuTRnyZgvMpMvLKlY+TKw1jnKLjxlngvGZUfKGc48THYc+HLRjLnGTwc5Y2G2HxmMsnZWS8pmTk4445Rl/CXMYryj4nFPFSvkWxjw6TZTHnOGxNw4uSuTjK8TR5jPwzJWeSqx40rG5kyWWTck+TE7DOVsqZTlPKNlka8WWJ2MxuHZNMt40mcWmXFmXFWLWHHmNxp4v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_48 : C (0x10000005000400400001000000000000000,0x2000000000000000000000001002082000015550500000000000000) :=
  ck 19 "B48M6TyZZxVlmVRuUytjHHjU0ysYPK8pj4LcZHZ8pmWHScOOsbJmU3FzitKkceVy5ZUzKbymNlZKzSTnjK2TKcmkzxaWcqW4xnGpw2Vphs54xsw5NyWM2Nyco5jOU+MaycpU8NjcacWVPyFwy3Di4PyamLPizRk3FqU5cmbkPDnKqeRzKjnJjmMfJTk+MdC4zM4WmyVPLxWanGmO4aZY4dOXP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_49 : C (0x5000400400001000000000000000,0x2000000000000000000010001002082000015550500000000000000) :=
  ck 19 "Bss4tGkx4V8p2GxszUrSm4ZnKZWsOj4xyoXcolzh/GTYtitGNsxjj5Rl0M6OTjWx5GsY3itFdhk2OGj8o+D0NlOibi1lWUZnSm8kY+NG4aTbI55TLLOUpsqcZzGfDGeKtlF+KVFvFORuyOYrf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_50 : C (0x5000440000001000000000000000,0x2000000000000000000000000002082000415540500000000000000) :=
  ck 17 "MajcZyPEs5hbOTcTpOFeTFbDmLZMnDfDK43xljllSbZLLHI3GUziszw1eSybGcZilfjKk5cNOXJLjxobYdjRsecPxmZYrLGnhzI3k4smZ4ivUNjjORvJjLyoyc5OUmmcbGfC5hfidGymwuuB3GZS5J8M6SjzxWTS5ZWF2JuRnMpa/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_51 : C (0x5000400000011000000000000000,0x2000000000000000000000000002082040415540500000000000000) :=
  ck 16 "BKsWHOUcWXkTyaeSibw3jROmM8lZ4rSyzGTnxOjDthauNWRyjG/GZUl40yYsuNjcHhuxWN4xypuLJw28WOWRszmHGlTxqcnjJxOcljOMzjMhfw1ONLhucWZZPjHFsrDZYynPDk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_52 : C (0x5000410000001000000000000000,0x2000000000000000000000000002082040415550500000000000000) :=
  ck 20 "LMscWGnFOvDK8OaNHJ4eLjY3KYcbjZyaM4h1ywdxjpMzjTOVxpmUxuWSjc8lp5TJyZGcuMvG4cnHFqyixeGsuR5RsfyOG2HVRWnh0WsqLHjOJ7iaxYzymR0c5NN5JOTxOMuS8llLpFTZXyYPLin8llhniyoeLHjeROobcLmXibDw1jGyvGHPkXMcqXDF/Iulh0nk4mZbMmjmKc4nPiycNsqnP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_53 : C (0x5000400000001000000000000000,0x2000000000000000000000000002082050415550500000000000000) :=
  ck 19 "CnSjrDZbGovFF5RquXDo0Y9KrJa5D0oeU8i2R3kY8lxjxOV5LHKM05cZ5UcotcpjkrRZ8LOM4zKsPxlOMhr5LMqyWcOTPjUyjxcZZVZMWXoz8TjZjMc42UZleTGxzDTHZM5Uq0lW8MuG42M+M0bKZjHHyZkryZYczFnlkspc8qX5NKI2VzxUrjUrKXKY7hZsyU+LG3JlOGfFmUsxVyalVZeTSluFlcOcbwuk5MbI4+HE8nJY1OPjHHD+UMcNuiyuM3JmMnK40L48llZOGyZym5MTlZG1yZZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_54 : C (0x5010004004001000000000000000,0x2000000000000000000000000002082400000540500000000000000) :=
  ck 17 "LGYzspR2WVLKvKpcaHkzyZS4rHOFsspuGsWuMxxsvGU0Z2U5R8lk4aVxrFWOcYzskrKuMrLyjaU0r5RWch+GnMZyZlOcRrjbxWLJxyN5LHJljG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_55 : C (0x5010000004001000000000000000,0x2000000000000000000000000002082404000540500000000000000) :=
  ck 18 "BQ7HGYys8Uj5yjcVh2JzY1THJshj2Y40fGhnHxaWWlYzHfGmmGrJyjxqxi4x5kn5UnMxrGRuMa4dcica4PM5Phyky5Ybyo0bKeUzknKxnin8lh0bHJh8k5XkxxowfwzmVGX41GyyVyoz40so8qOVOU8kuVZyTHyMcleTnxqqTkpzkccuSrJyZblLMmXGNwuSXj0ZkVuHLhqVcpjPKfhk9RMy8cpJuF2caYc+SYpm8WjDseKlyPxozlbGTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_56 : C (0x5010004000001000000000000000,0x2000000000000000000000000002082400004540500000000000000) :=
  ck 20 "FZk5mVHZVKWj4azGxTjlHyU+SxyylyVvDRymWTxm2HJymo8pjXky40ppXDVmVhy4cx8kcXnJM5VE+eUpZZM5UzPI6Tck2ybw5kzkeTMycVimyybmT5RHsqU8qNSyuYx2HRl8mUblPk0xpOLYc8NhuHMfKRjTxeNM/KWUWcmkficXKwXk8OMxPlKcnwO04qqXJllfkcnGkXjjUYvGK5ZVynyNLOVJXBvxlGyOP5KM8mONOPFZLGjzyjHkynL4qcsmcK7JocucOOWYyvxYuMzlKXFmU8jpVylkWx+Sw4ePKUy7hsxo441lymWmpTyo6TlMZllzG5KdH4c3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_57 : C (0x5010000400001000000000000000,0x2000000000000000000000000002082404004540500000000000000) :=
  ck 18 "TUmM6HweizYZ4knuORnjUpeSOU8WWnKnGm8ph4zJtiw5zhzE8jeC3MmZyM4zyjis5jHOUzUy+FY8mlK8WYy2WXDZTKsn5KXFpY0vGZ5MbI2cZx8aOTLk5Gk7JYrTeRbIblbGcj2SqwbJ4ZPeEuxOU3IzOVPk1FnJlUynsjxkdZPGpWTGjceTGy8jOXxlI7GVcpY5N5MnLjORxYxpx48mViz4PMbCyeMuxlmmTXhzDh8jcFeS5cR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_58 : C (0x5010000040001000000000000000,0x2000000000000000000000000002082404404540500000000000000) :=
  ck 20 "HGjyo5ZxZZSbJjxZYtcryWMXpGY15OVWSkuw4yePinI3GWTWUZysqZY1l4ZyZk+M5Mb5MqcLuUqHjMpvJkbLis8TjPDnwzpSylzkxlOymwzh4zKXMvjGWJbH4s4yOTPHyUZYtxLLli07illwq7jksD8jMly5Q7v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_59 : C (0x5010000010001000000000000000,0x2000000000000000000000000002082404444540500000000000000) :=
  ck 19 "MlcqTirLKj8YtcNodlGsY2jOG+KspZlxl8mlkNpynjDuLSNclktkzlN4pReY8ZqOWSy6VTUbyTZNTlODfIq44cxvk0cciznJVjR2Mnk8ljozZR7kWqobXFo5lyjg8zkj/GpWMdjGzlLGWQ7jxmZYtg88kuf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_60 : C (0x5010000000001000000000000000,0x2000000000000000000000000002082404454540500000000000000) :=
  ck 18 "DGNw5LlSvB4nxlWVRjysjZTuTGxVvE5OKVYdPhjodJynGWZ8SuUyuLhs0bxlh4cbFn4XMqcpppZTHkxnkac5UrK08jHllG3xlSzOMVlsMnjJ8o0bHi8JuNxmmN5JlcZWnK4YluJbjTTyZjLFlfIrHOT8R4dGck2HcZsU2LeJszJjNwrmjYr4OUdjTcYtpmcqVLRrktOYqM3KyZvGpjK44nMrkZpzGZeUsYcvSmfFYbhs5SZ5PkzRmTcaaU6Zxi1OUzf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_61 : C (0x405008000400001000000000000000,0x2000000000000000000000000002092400000540500000000000000) :=
  ck 19 "JnFcPMpk43JcljZYeJrjLPGhuTDpzxHkzRm1JLmWHxlLG5M8eSpzHiRvKaLDvCrTjY3iljOY3GlxmVxizJ5PxHknlJmcnwPqNNjMZZcnxSzOWKnOUqcYs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_62 : C (0x405000000400001000000000000000,0x200000000000000000000000000209a400000540500000000000000) :=
  ck 20 "EpNpxxmWGeRtJcbyjpjQexTnMZpPIruMWw8G2NVw5ZTyLJ4c8YdjPkzJnKNlyR4uTcZhTmeSs4yyxPxYdOOMzLXKjlMcbHYb5MlcUtmVyZjMp2McvJUrkcuMsrMuTw2lM+KscxySuNZyNjlw2jizbFZ8ZkxrjNklsqeRlPKWZ5McWXONGcY2G3JTTOWPlJmTHmUzPGVTjyKaeRV3jDnJyLmPKyni0oXOcU48aWOPyNOmLRrhsyV4weZTyOUx8VZkzlIz5Jyy5Mp/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_63 : C (0x85008000400001000000000000000,0x2000000000000000000000000402092400000540500000000000000) :=
  ck 15 "CZTlPFHlMblVFzyMtpLlUy3C4m5GsbkjxyOZfBrOWTMeVJnlRw2Y3xjlksbJVp5JylpjbjM0meStLHGM3FnJaPJ8ZlMaeMPKeTmUtjM4qxaF3Dqf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_64 : C (0x85000000400001000000000000000,0x200000000000000000000000040209a400000540500000000000000) :=
  ck 22 "TGjOjxjcoW5kzlTkZxVMeZcZovIsy8NjNOOLYpfjKLPKpHY5xlxkbOUw6yll4bOMydyobitRZ5McOeMyeHKd41JtGXIzcmU4vFjk8Nic4zYc3hnSMnlymlXGcpksXkm05kt5E5nJrKxM05YzxZnJqStlRvE2Syy4zhabNiZnSvwzjjGUvJi8mVl5TMoeNlw2YyflJwzyON8GOXKi+NMsqis8NotzlKVZNh8o+Uo8M2VO4zNKcpjMuybKZLbJoy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_65 : C (0x10005004000400001000000000000000,0x2000000000000000000000000482092400000540500000000000000) :=
  ck 16 "ByyhnymLSp8otsONmMrJleSzi05M0ZpPxknE+JLPK6GjyOci3hxjw9E68YbGXhcyNmHcPjMVmNSzw2OVwzfDjUzLjJzYzMqcxsqOPkoXzSXDsN8TpYHzmJxsjypmUrHhycp8mm5LRsnJjeJycNmmPDk8jOU+KypY02Zyk8Ho1f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_66 : C (0x10005040000400001000000000000000,0x2000000000000000000000000482096400000540500000000000000) :=
  ck 16 "0K3GcmacOTjKxs4ysOcZjXJeJbDyOG8Z8mOTjSuS2VRqi8a5LyjlLk5hxmPGnJ5GjjyeVMPFXLGT3I41ipybKeTRjmHcN41MZxh88YuONTKNnjGaM4V+HJLjy5RpxZlj2DO0qacjuSxajyVYw7fGZSTxacNrF4PHLksczP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_67 : C (0x10010005000200400001000000000000000,0x20000000000000000000000004820d6400000540500000000000000) :=
  ck 15 "BTMpxWWOck2WPJOU8mHkbkzHjM5SyWbcZmMceMzk2HcpmZMuVHjPDNWjWI53"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_68 : C (0x4000010005000200400001000000000000000,0x20000000000000000000100004820d6400000540500000000000000) :=
  ck 17 "RnRmYnnKOUjysO5M8VjjMmx40eG2GcZ3C2Y2NkyfFaWVOTGeUycxvKNkzlSuNI8peLRmycjZ5MOmLcqnKj5VKN3E2TYzLGspsWMzmcWTuNGN0OwuWU+S1jSV0Z8pkbNjNyplLlU40blHI5YzlTG+TMpXKsoyz5SnJxqXKi42K+LQ6TbP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_69 : C (0x10005000200400001000000000000000,0x20000000000000000040100004820d6400000540500000000000000) :=
  ck 17 "VKbRpY4blGyzxqMOsm2VLK8HhzHkyx8OjcqNZOUmoj+VNjLNB4a2xuTFyeRyZPGo3FJ5PKKtjicVvI7xYx6Kx4YfK2Q+Do8rF5HRshtmyWZPlMsmNkrKyuM8pWVkefGmOOGzHk0mxdkrLGsVljPk0LNYuSc8OSePi0ZxWOS4byh5kssvJ5I3LKFeF3P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_70 : C (0x10005008000400001000000000000000,0x20000000000000000000000004820d6600000540500000000000000) :=
  ck 20 "DG0mWNZYeM5G8lOY2VMs8HlYK2ccbkcZcdnGZlZLI7jHDvE4nG6THNPIjyuNVkxo+DsXGquRysXKbFj3GmOVjkq41GrjMxrHw2Y5SeKHbD4dHlUpjw3I2h3jMW5RqZi8LOS3JY8Ll40kflHRxjcXlUNlS8aVOTHw5Ux/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_71 : C (0x10005000000400001000000000000000,0x20000000000000000000000004820de600000540500000000000000) :=
  ck 17 "NGxxmTMvC1lZUcp8mUyssnlLMy5Txo4zhZ1krlPE5YzOR0pxjyw2njZTC3JXDo+MWdxieNjUxuNKbJw24qnDybGcZOaT5UTwbLjwbjM+MsbRbGg5l44xPHyjjmHJ6TKyO3IuGznkyWxlS8jOU+TRjyYrJXLlPItljMnJnyY5K4zKs8Los4a/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_72 : C (0x80005000000400001000000000000000,0x2000000000000000000000010482092400000540500000000000000) :=
  ck 17 "TIuZOw4fKjWMo4/DLk0ycacZ5jMxrGmMuTG8XjTHJlxyHs8D04eRkeN4tGyH8qSseJeHRjbPFJ0m4nOLDjcmlxmMWktyfCbYfjJjxyo7KaYzVlReLcpmZHLix+SjHZcHjHmMzxp8mRleR5DlZR2PJpOKdjSxvGaY+G0mjbGcmxkZ4p5jRnxplTk5F5YZfGcqLQ64bFsmeTeMzDxZxjOaNxso7lGzJxyY4p05Tf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_73 : C (0x400005000080400001000000000000000,0x2000000000000000000000090482092400000540500000000000000) :=
  ck 18 "HRsaychyborYzPGZkrManGnkZxvGlJ0O8ZhzFuRzMl4dGcq5RVmnGqLcY5kstlTF8TjUucTOZl5VUwnqVnPGSnJtGbjSsaZnGNp5MqeMaTyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_74 : C (0x10000005000080400001000000000000000,0x2000000000000000000000490482092400000540500000000000000) :=
  ck 17 "BB5G8Y2Gw+UdkbFsdGWnhxOmOXGOZLOcmfKmSrLGeZVTDjYvDw5J0vg8xiu8amWVFmXDk3RjmblGzG0uHD3B5YaeTGpxY4rxT5NFjlj8WG5JzlScnKmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_75 : C (0x5000080400001000000000000000,0x2000000000000000000010490482092400000540500000000000000) :=
  ck 21 "FScrI5Hi1huLSxh+NMaY1yWsabJjfIPmSrhrLF2Ux0rGfDHotizDblKxqU43OUsrGncYxspw5eNQ8eNIxuyNrwbMY8ZZcY8LlYyyhttyTTmSZcWaNcuMwzqyZPOHMcpy4sOWyaX5MzGZmYmeKylxmfJWHxlwx6KXHPhacWYzlKsvGZWVhzlSylPLyTalmGPcOHYfhyajOVOLKvJpYsxuR2MbHHxReJ41LPDoVPY0azMuXGZMxuRxyi+SdYxxvjSyyTOjF5HylUx5StLKXJnjRpcbykx5Q6c4WeTOG1yph2Tf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_76 : C (0x5000010400001000000000000000,0x2000000000000000000000090482092480000540500000000000000) :=
  ck 17 "Cxo8TjTFnkzhxaXDo/FWM5keSjc4sO2NLGcyXymWKdlXGjk2TKnMPi0zGjnMcZqVlfCzhcuTGxxnJmcOU5Y44c3KnI2VjT5Gxl4bGyll8NinFZ4xacY5Nj5TQ8OmLHyp4mU8lM8po4qPjLQ7ymLWMyx5Mef"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_77 : C (0x5000100400001000000000000000,0x2000000000000000000000090482092490000540500000000000000) :=
  ck 16 "FzIbOHjw5SnnGY3GjkuK42UcZcsnyZmWMsxrItOLOSvjHGW8pYtyNOVLicmY+NJ2RyOyi5sZHyk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_78 : C (0x5000000400001000000000000000,0x2000000000000000000000090482092590000540500000000000000) :=
  ck 18 "BI8qlWlcyk1JbllQ7Hk1A+xpaNPhszMOdyaUxylsaRvGPJky0Z8NmYxzLjJyM8x8ozG+OUNyxqonRvxHG42VlMZh8K8U2Nk8lo1LeSjk5Q/HKY8O5RcrGjG45LQvkbLcOjWVTylPIqdGnis2Tk3jMlllM8jFeUsk9i1xYrjR5VK8OZizFs+Uo8mmXKHFuLM5WVMNZ8R5GjuPDaoc4s5MbfJZjMrlDcZHKuVyZeNNFZcaxjcqrjMxl4zI7GcqxmTk2RuxWRzjYdPKWU4y5M43KkrK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_79 : C (0x5000050000005000000000000000,0x2000000000000000000000000002092400400540500000000000000) :=
  ck 14 "Fw8clZh1K5U8qMsZyZ41KbkyL8Y5LKnyocrkys4zRxOxfKJ1GY+LidMqZjks8N5KrIrbJjlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_80 : C (0x4005000010000005000000000000000,0x2000000000000000000000000002092440400540500000000000000) :=
  ck 16 "MmyWM5XFmjaNJxxpy3KWNFuPEsuOFcxuYqyuUrJxw+NylKO5J1Hi8hnMaH4ypxc5X"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_81 : C (0x400005000010000005000000000000000,0x2000000000000000000000004002092440400540500000000000000) :=
  ck 16 "BGcWylM5U8qhsbjTHsORyZuGxmk/Djkap40adHkx4XJlZyZnwZzmonYyG/GR4seSyV5GNWRbclZlxl4HyTyV2S0fKUnjZLGcxpxqVpeSXLDf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_82 : C (0x40000005000010000005000000000000000,0x2000000000000000000000404002092440400540500000000000000) :=
  ck 17 "RnDclmTwynJ5xZM7GZR5KbGPxM5OHLZKzG5SKvJjbJeUUzjbGTOVMyvGpeSTnRxweH8mVKbizYWysZnHlJTky4c8my4sspaOyWYvZMxnyhrotOJdyG4bOGeLK5SynJljyrGlSzi5NypyiznlVKzGZZU43Kmh4zcplnlFxXGsLi2PFcmjh+RwfMLyxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_83 : C (0x5000010000005000000000000000,0x2000000000000000000040404002092440400540500000000000000) :=
  ck 18 "BHUnGNwXmVlpHONI8HvB2ZTykbOFlcvJjmVHGyPItjykPLmcZHG6TPJklcrjH4abKylSfDmNjeTSmWNxqnKZ8Wk5RnI5oreUjZx5JmVPKZZ5UOyh5k8Wi9IaOXRZuVMu8mRzGNyuRPhrRWjeHSWjlyjNlcVjZRrFZ8Y1MR55h4tR8mf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_84 : C (0x5040050000001000000000000000,0x2000000000000000000000000002092400400544500000000000000) :=
  ck 13 "BVMmk2Tk3Kh4zyjlxmS0zic5GxZM7hsnxmONZjjMzLFeMf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_85 : C (0x400000005000050000001000000000000000,0x20000000000000000000000000020d2400400544500000000000000) :=
  ck 15 "SPKljPJorYXHxpNkuUrjMjZfGMpuTLDh+TJO8pNWUco+UysWmXkTjysuSzw5izhww+M8WOXknQs8jeHFjfCzkwbzjM4eFxpcY+KuMv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_86 : C (0x5000050000001000000000000000,0x20000000000000000004000000020d2400400544500000000000000) :=
  ck 18 "FSxyi2w5TJeI7lHKjXyVjSzw5hzliNynJpXlMoy7KuUNjx5KVysVmTxhzlVS8aaXGZnkmjSrG8aNlS4bjPEN4x6NSzw2MszZMy/KUbJbkp45DZybGeMWyytitRyPJ5Rllw2WcZ8ZUxPI+QfDbLGM4s0bkysqHyfhnFuMVzI7HGm4yNtKplk5TcnGTLLlyM1lNOVN8C84scZTceWDk6NcTG0quNFvGmWU2eFyTlxxrhtHJxmUtw0eUeZU3I/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_87 : C (0x45000010000001040000000000000,0x2000000000000000000000000002092440400544500000000000000) :=
  ck 14 "0OxsOYzhcfB5WSxmXFeMvGTM2OMssaXlMZj4cZzyY2WWNDl8orY5TNhcayWv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_88 : C (0x400005000010000001040000000000000,0x2000000000000000000000000042092440400544500000000000000) :=
  ck 17 "RnJOZU4yzxqNaHcZoseHPJZRnlGbxh2YrMuGbGwx2Ur5TM1Uacm8SxnLHLE5Np4MuycxNLsZ8YPGcp0eQj+VNykbg8T4th3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_89 : C (0x40000005000010000001040000000000000,0x2000000000000000000000400042092440400544500000000000000) :=
  ck 18 "E1Mk5WHJZnKp8NjTKfEPLidk4nyNpcpNMmN6FnFzjcpTZMamzlHhzGxV0vGqYzibM5VZGPWMbOUeHizLyVozjMeTUnFZso3krJ5MnHiZxPKPxlR4sy4ybDlcU7Dk4+UuUnI3GWcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_90 : C (0x5000010000001040000000000000,0x2000000000000000000040400042092440400544500000000000000) :=
  ck 18 "saXMZyaaY0y4Wlk8Z8MPiPjQtvKTGeZG4nTGdxqSnYjbONPFi1YmzLjDs5HTDZXicbLymjU1lWVOVVGPlZFspitnFa8ZOoxyxsmZXlMsbjZMrLlUlZistxVDnbE2T4dRpThcTj48mlllkprycLKth44zxNl8lqZjSdOKZY8Zo8Xh0Oi5ceRcspzipyyWxmVOM8Zxi1ljNxWeVE8aRjeR8WHxDuoZnLjMdyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_91 : C (0x5000010040001000000000000000,0x2000000000000000000000000002092440400544540000000000000) :=
  ck 18 "LRpcaY8ph0W5lPKS4XPDoycbkx5OUa4zGymLbkzJS8pkduMyyNyV2GrGyVjcMdotfJjlHjGdDWUzyeTLZTJsZeDmM5yZR2xmV8Olo0mWPHJ4XDZ8NmLOLGk4bxDxzjjXh1UM7KZacmitI6XlVuUsOwuM4/FlLHGTuRblGjdFv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_92 : C (0x5000010010001004000000000000,0x2000000000000000000000000002092440440544540000000000000) :=
  ck 17 "BEzxbB8RqcN6So3Iy/MHOGsczhcNyqnw0aeUrZSnJh3Dnxpo1LyjVZTOHmP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_93 : C (0x5000010001001004000000000000,0x2000000000000000000000000002092440450544540000000000000) :=
  ck 15 "HDbFOxpOPDsmRnGeTsqUeRxsZY+lhyPyWhyzkbjxVLLjRWZhTy8mWZZeHhyjnFrGfDJjzKeGypXlGPEuf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_94 : C (0x5000010002001004000000000000,0x2000000000000000000000000002092440451544540000000000000) :=
  ck 19 "srJlcNjjyWWNlM5LHhvDqOUtjjMp4bMso1o8oc5XJZLMcj+RyxpsaTk42xqZeMsbFpTZXKNeVMh5xOG8jmxOXk0crGNjcp8pjVLk1i5VLR4yxWcbGPkZnGsmTPlSbKlwyb4yrKnyjljTixy4rJnKjlsmZWXjNLGbGLHjOl4WbDpcZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_95 : C (0x5000010000001004000000000000,0x2000000000000000000000000002092440453544540000000000000) :=
  ck 20 "FzIzlyo5SynZLLR8aTozJXyZktLyOHOTjWcmHG44cnORxwuxyOWRvhymzGmLlyLhz4zDjjHjxk1ysmWi5jNLeUmPJlGPPFqUmcmpaeR05NxqTlV4spqyZlZVLyNlk8nJmSd4ybDWR2yU5lM8NOVZXyY2S2Sx2LJcS8Y5eDjxYtsaj5MXKY4eXxWSrRlTMeTkz5VJZliy2cqeTTCuHOLG2SeG8ZjWWVxmWHYycyWdh2TeVTFqsWZXDslHGeHjTJynxmMc5OTjPGWM2G1lOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_96 : C (0x5040010000001000000000000000,0x2000000000000000000000000002092440440544544000000000000) :=
  ck 18 "CsxlOJnG8Yq4dmUx4x1YbJnkh9EvKiuJZy4tFO8ajMO5R0pz5RspmymxK6PI2TONcWlozkzityotI6ybmM/Bnji05MccJ5PkR8YfBq5RzGzkM35UssZPI5E5zxphzkbZONLMssxbH5EtnGLhzlysjSNrZJzkx5G8pllo1i3k0cMc5k8qF4c3Dk5RvFjTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_97 : C (0x5000010000001000000000000000,0x20000000000000000000000000020d2440440544544000000000000) :=
  ck 17 "BXJsyVnDYbWODsnicnhxw8eMkrOXRTmOXxlZI+UzJyp5OD5HMnJNyahuNbG40NspuRxcVycaZkWfJxjh43jGXJpM2UycZ8ZpONclw2g7ON8Y1jNMLxWcTPhZS8xaZTw5kcfJHiadipzyNS5MrlJn5MxibkbyMrk2SvKDecWLjw5OTYc3ka0qYdHLyZTjkvE06WSVfxlYdDeU4plyY+Ssmcch2YvjKdJsmlKnZU2Gdxknh5xmHTk+FXGlbFLKafDo4tlR8YbxpWZWM25K0yY3JUfKpXJv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_98 : C (0x405000000010001000000000000000,0x2000000000000000000000000002092410400540500000000000000) :=
  ck 17 "BxwzK8qcLieXCseI3UnhYj5xXkrGbOE6jcR4WLl/FmWUrIzhnUbuUcycmw0ablsmeDbKjHl8WlLUauGeNUqVrweSZFs8aM+MzHjMlLHyUaecNHk5jziM42NYrLxsHYulkqOcrlJo/DuM0nROMbjYx/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_99 : C (0x85000000010001000000000000000,0x2000000000000000000000000402092410400540500000000000000) :=
  ck 17 "ExzGWxR4bPFZHcNlSweY18jKeGdB8aZK8ZplQ+WPlNMbFi2Tlw/GlG2Q6HyHyk7HhZTyk8ofiOM7GZZyfDi2i0Y8OinXKZnkdJXFnFmeRjyJtLmLRvEbO4xcMeZch5rJi2YrfFZIvGY1yaTyYtPhscyppljcaZiuUc5xYeZTJ+M0lspZnKaOZeTKw3GmNyyU2ZORzxaO8SY+KNxlyykMvcZ5MyllTNyppcOh6c5KzNJinJtyhy5LHUq8ZjTi5PDkPOQ+f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_100 : C (0x2005000000010001000000000000000,0x2000000000000000000000000482092410400540500000000000000) :=
  ck 19 "dGmaMa2cVlZjZwl5M4xdxjR405Uj5SyOLcVlxpXylKly4w5zkycY/Ic41izRcZZY3hccUZ2L0OHlMrI95MzDwtmNl8qYsuKVuaJcxljeUxsZY9ORtLGlmOS18WWJrhx6VSaUNs8lhvKTw05TuJmxnKZLLypxw6NNHyZjKeNxpo2NeHUWNsaYmzwzsjmxozo5G4pzJs+TQsmeVxh0K78YmxeSnHKZyaWyZuKOsFeMcZ8mUdxjYrjg3GWWX4ypkfFk0vKaVi1PFjh4zf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_101 : C (0x400005000080010001000000000000000,0x2000000000000000000000002482092410400540500000000000000) :=
  ck 13 "DlZcWYrxoblyGucmom1jNosw9I4/Gk5P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_102 : C (0x5000080010001000000000000000,0x2000000000000000000000402482092410400540500000000000000) :=
  ck 21 "DMyVyNpNHlJXxZNOY0o5F4o+bGTLGeeJxmszhzKcXFj8WYymcpmXG40zJuUOmZyOTONxuC43DmxxY/KNjR5Lhsc5UyaljUeHSyLcZpym8NpNljlI5zOOGysWzw2LRuYvGVnjLKsTHmVcZkW3KRvDF3jVE6MNx8WGZ2HY1xWorLlRps7GpnGfDjZSY+MacxrKysWMx2cmTnhp0bDlY3I42Xh0ssrkynSmOw5kq2SyrcpVyjWXGvFHoXOVMaVLk8pYrcaPjRlyozlyml4cnGnJmeFsk8WHXE2lONjxNuRZGc5cOi5yMnh07GY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_103 : C (0x5000000010001000000000000000,0x2000000000000000000000002482092490400540500000000000000) :=
  ck 12 "DJi4zXE5TJ8Y8NMyrlcknHK7"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_104 : C (0x5000080040001000000000000000,0x2000000000000000000000000002092410410540500000000000000) :=
  ck 18 "FTQePGlNxONmNhdkOcNvJZXI1GPo0XOS8LWHLEz4cnjZMyNXIfGPkctSYtKpeVOTJvDi7yR4zmHRxY8itjh1ynY0mzLYcZNmcmYs8I8Z+MpxcaLynC4uH8aOUcLLblZSzGGzhtmNzFY4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_105 : C (0x5000084000001000000000000000,0x2000000000000000000000000002092410450540500000000000000) :=
  ck 17 "KsoyeK4llyfKY5lNyU4OO4asccplyS6mVjxO5MZOTPJR/JjQzY3lJ4ccHbkWyUbZcmkWcmvlNJjcpypWMzlxTlWOxvFMnGwuU+NKxmUvlDlYsZU7xozw42Sw2+McY3Fv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_106 : C (0x50000c0000001000000000000000,0x2000000000000000000000000002092414450540500000000000000) :=
  ck 18 "BJxpk3GY6XJitlNisV4dGnDacalnlFzK4qbF0pOU3hsY6xmHxsl8pNkdlFjG8pmLZcOXjTJnKWHLh+UrMOI88LOLivwNlXFs4cobxovJTnjTG4scZpcuNJyTOWMy3Jk1jY+S0xUcsdpxOVGym5K+HSlslxsppU8odjOHsjLGM+jG/DmS4uLLHhqM8VLh3E+Dk5Uy8sWWYxb5HI8LZjh8v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_107 : C (0x5000080000001000000000000000,0x2000000000000000000000000002092454450540500000000000000) :=
  ck 15 "FE5S4xlcnG8K5ZYc8YzmRjeSbMpsaNZcjN5KVcpymV8mTjjJ0meSxsZZcVZylk3w5ZhZnODcVllyop+MxMvxaRV4xcY4s4cXL5SyZrKjlSc48ouPksnFobjLDXxjNlJzkOcuQ8jL5SqzDZvkVyHnEeVzC5k0sou8mUblF/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_108 : C (0x405000000080001000000000000000,0x2000000000000000000000000002092490410540500000000000000) :=
  ck 18 "DMYXYI/Ran0OU5VKXHcmTMeSpfKlhp2VErVic+TVDcXGmpXlMOcp8MsyWPqUabGjcB3yZnGSfws4xbkZeIcvB7KljMw/kqyyOyNi408mxJxbC7jUsrYyvyi5KjykrbkeC2nFcZbjGXMWNNsjxjxnI42TONwdYNzjK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_109 : C (0x10005000000080001000000000000000,0x2000000000000000000000000402092490410540500000000000000) :=
  ck 18 "JajKVvKsWlh2NS1I7hOZtxZNOLFlcN8OC1JrjTjKXcljOVyO5UdRyWXFjOHJvKo6NkN/Dg2VzJeMscbDZ8NlHOSHsplsmynlUw5bGNjyjmMryaU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_110 : C (0x5000000080001000000000000000,0x2000000000000000000000010402092490410540500000000000000) :=
  ck 20 "Ejymod0MxPOTZHMp5MWaG06cpk8Y9jJk2J2wp4ayWbjkyWcxY3L8jizLjRg/FLis4/GonRrJ5UuUrHjkmYzjlom14XDo8M5eI8OVDj8plUuH4lOczKHHZWNGxuRyTw5zGGy/GTZRxacO8lkdkNszkPSZ5U/JLkZdlho8bKTZw5jVxZHMzOY0WzwZ2K3GMZxs41RzG+TC2G3GHKyjPJW4rKviljY1sapSzSpVHk8lnlJ8PGmOS5Tg6TfKodSbisZl2KlycmZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_111 : C (0x5000000000001000000000000000,0x2000000000000000000000000002092490490540500000000000000) :=
  ck 19 "zLHDWkmzNlHOJypizL8WLZZKeFnIuV5VDWNmUzylXxjZZlGzkpuS0s5LMbhxZy5U0o09E5x4bFPSlaeJPKWcmlHcOO4dGcVpktkrbJHS/ENtkmNyY+Lio0eZMq8lYuclmyM5nwepMyzKPGYtSbDpnk+UWjTeGPgbnG4yyZlOsWnJouVlU3JWZOJvGWiPY1F8OjjS5OVPGOljJ2LF/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed1 : ClosedState 218 (red1, blue1) :=
(br 66 (br 94 (br 120 s1_0 (br 64 s1_1 (br 104 s1_2 (br 96 s1_3 (br 136 (br 40 s1_4 (br 48 s1_5 s1_6)) (br 48 s1_7 s1_8)))))) (br 100 s1_9 (br 118 s1_10 (br 82 (br 124 s1_11 (br 115 s1_12 s1_13)) (br 115 s1_14 (br 91 (br 130 s1_15 (br 124 s1_16 s1_17)) s1_18)))))) (br 68 (br 100 s1_19 (br 94 s1_20 (br 82 (br 136 s1_21 s1_22) s1_23))) (br 70 (br 78 s1_24 (br 92 (br 82 s1_25 s1_26) (br 102 s1_27 (br 82 (br 98 s1_28 s1_29) (br 98 s1_30 (br 74 s1_31 (br 122 s1_32 (br 114 s1_33 (br 138 s1_34 s1_35))))))))) (br 94 (br 74 (br 116 s1_36 (br 86 s1_37 (br 136 s1_38 s1_39))) (br 72 (br 82 s1_40 (br 98 s1_41 s1_42)) (br 76 (br 98 s1_43 (br 82 s1_44 s1_45)) (br 82 (br 64 s1_46 (br 120 s1_47 (br 136 s1_48 s1_49))) (br 90 s1_50 (br 64 s1_51 (br 88 s1_52 s1_53))))))) (br 100 (br 74 (br 86 s1_54 s1_55) (br 86 s1_56 (br 82 s1_57 (br 78 s1_58 (br 76 s1_59 s1_60))))) (br 82 (br 118 (br 99 s1_61 s1_62) (br 115 (br 99 s1_63 s1_64) (br 124 (br 98 s1_65 (br 102 s1_66 (br 93 (br 136 s1_67 (br 146 s1_68 s1_69)) (br 99 s1_70 s1_71)))) (br 127 s1_72 (br 91 (br 130 s1_73 (br 136 s1_74 s1_75)) (br 88 s1_76 (br 92 s1_77 s1_78))))))) (br 88 (br 62 (br 90 s1_79 (br 122 s1_80 (br 130 s1_81 (br 138 s1_82 s1_83)))) (br 90 (br 102 s1_84 (br 142 s1_85 s1_86)) (br 54 (br 114 s1_87 (br 130 s1_88 (br 138 s1_89 s1_90))) (br 78 s1_91 (br 50 (br 76 s1_92 (br 72 s1_93 (br 73 s1_94 s1_95))) (br 102 s1_96 s1_97)))))) (br 76 (br 118 s1_98 (br 115 s1_99 (br 121 s1_100 (br 91 (br 130 s1_101 s1_102) s1_103)))) (br 91 (br 78 s1_104 (br 86 s1_105 (br 90 s1_106 s1_107))) (br 79 (br 118 s1_108 (br 124 s1_109 s1_110)) s1_111))))))))))

private theorem goal1 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed1 c hn
  · intro x hx hb
    have he := redFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


end P1
private theorem proof1 : OMA.W315P110Partition.H1 := by
  intro c e108 e110 e97 e103 e109 e217 hcase
  rcases hcase with case0 | case1
  · exact OMA.W315FirstRed.P1.goal0 c e108 e110 e97 e103 e109 e217 case0
  · rcases case1 with ⟨x56, x58, x60⟩
    exact OMA.W315FirstRed.P1.goal1 c e108 e110 e97 e103 e109 e217 x56 x58 x60

namespace P2
def red0 : Nat := 0x5000000000000400000000000000

private theorem redFacts0 : ∀ x : Fin 218, Bit red0 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 58 := by
  dsimp only [Bit]
  decide +kernel

def blue0 : Nat := 0x2000000000000000000000000002082000000000100000000000000

private theorem blueFacts0 : ∀ x : Fin 218, Bit blue0 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_0 : C (0x5000040040010400000000000000,0x2000000000000000000000000002082000000000100000000000000) :=
  ck 15 "EbMVqjHhnFZw+JsZOXJwzvI4V6cyljHZMxlyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_1 : C (0x5000080040010400000000000000,0x2000000000000000000000000002082040000000100000000000000) :=
  ck 18 "DMxNG8cWaVWTXI2VVo2U5GyjnJnFWHOHeUrNI41ZZcRqeTR8qlWNjTeUONKZc8lTmfExuWSnLKnjRbFjxk40Z8acmZTnyqK2WVkcaw2cqblMph3GPDbGVuTSjnJ0irxlYzw454xzHJnKjjGx8jyZluRsssWnIdlnKWTOUvFlY8mmXwyzh5MZ4OK8yM5LeUyplxhzuGa3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_2 : C (0x5000000040010400000000000000,0x20000000000000000000000000020820c0000000100000000000000) :=
  ck 21 "LJxTGaT5xGyytLji3GaTZLLcouNlcpjM5LMuMtOUZxXKU5Hk84XLGyblMspmV8qoXJxeMsbkxsk+Qtlo1Y0OzMXjGxpPxlQ+MzHHlMvJLk2yY0a/JZlOTOMc42OMcqlnllYrRaeTLHJjTktxmUfI5eGcsscTyo4zxHWXkpxM5ScXPFo2V5JPKcmTkeR/GWFxw6NpPGWjeLJayOTZjSt4xnkaXDqbFM6ONyNLlOKHeU8sZYxs8lI1OPB1mdkdHGp5TfGJeM5Rs4w7ZMiuNyDeSP41MZOI/G4yssGyscWTw5iTz8qHjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_3 : C (0x5010010000010400000000000000,0x2000000000000000000000000002082000040000100000000000000) :=
  ck 15 "CyxKca42VcGs6UrymE5zlNHkdnJjTS5NKxyo8nKNZXlScZxqTONypafCdqMzYzjcOR1mMv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_4 : C (0x5010000000010400000000000000,0x2000000000000000000000000002082010040000100000000000000) :=
  ck 20 "BjxSqznBuypHwcWzlKLyZ8WobF4XJuMjya5LFlOOZcmZWXFnksWcpkyrG2OTxY5lKZ5VHGtyU5S3JkyuHM4z8pmWOOVi1kmxw2T5IzxjZZMxvKceFsuMyczGWaVLyY7JjbiZcnDhsTbpLK0ozl7GNSvKlLZU0lxri0asa2VHGuVJWK8VrL4plWVpcqjx4ljnD8ZmKxOOMvJYnZybjLEs8NZcpOV4qPJcZUz4xxWR8jjD4ybks8vGWTC4zzkxuSsZjxnkrFbHKWTnJp0RceFujymM41yjM1uVI5yqyjF2Uw+Lhpx8WUyuWkZxvJTkbDuXlTFjkTuTMpzPJkyuS8v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_5 : C (0x10005000010000010400000000000000,0x2000000000000000000000000002092000040000100000000000000) :=
  ck 16 "B7DmTGbEfknYPK4yyfC4bY3FmThzTHPI5Rtg8PJN4zJ4qjxvJYynKOOPLg9GPJT5SljcZLk8qkfixsVi2PI4zleHLRNlXMZlZHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_6 : C (0x5000410000010400000000000000,0x2000000000000000000000010002092000040000100000000000000) :=
  ck 12 "zJDyryph45Q3Dj8TOaWLPGHMWlxnkjtLyjY46TKG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_7 : C (0x85000010000010400000000000000,0x2000000000000000000000010002092400040000100000000000000) :=
  ck 20 "EcYzw8liPUTkvFpeRrGjkdplxoc6XJmTPkbMnHkWxljO8mVUas4ZTmN8mZTlSnHMK+KtjDqxrI/IXJuTZRvKiniszGXjRTxkuHPDG6eTIr3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_8 : C (0x80005000010000010400000000000000,0x2000000000000000000000010082092400040000100000000000000) :=
  ck 18 "cY3JyqVUrI3jZXGOVTOU2U03Gi2TGOVOU8o2HxWuStSLweM43yjYZcjeFmwzso41lk+UxuM0yNY0ynyJcuM40a4y3DPyo2G2TDqVcqmxmo8irmWT8Y0rDmyp5KT3KkL4k5OyjeOMf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_9 : C (0x400005000010000010400000000000000,0x2000000000000000000000090082092400040000100000000000000) :=
  ck 21 "PKaPGmcljcmTjZlI1mXJTOPFoz4XkcOcqjxj8aU4c4bJ5QunJxmUdyj5ScsqYypfwxcmaxpo42NyZS3khrZTxqPJWbDZl5NMPxk4ldkrMzicw+TlJtJotw2M8TnFnidxJuNLkjrDZWTY+NNRVY/JjGZbi1iZxuTSxlK9jRxmyqWK8ZOlKy/FYuD2HHkdGnFWyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_10 : C (0x2005000010000010400000000000000,0x2000000000000000000000490082092400040000100000000000000) :=
  ck 20 "VJsRyro3GicsNY3YnSo9cmqMcyrlSuFxmxVxo1nI7KxqfFTMTlchvhUj2crJnjKxzhnYaNzi08YL2GXjM4a0MfKXGcTZrgvJsj40ysOH3KqStlRZnJrlHMbKVx4pjnQ+UZkfjMwuczDa40rJZxqXGWTG/GaMriyclcNk3lMxyZspk5NeGVrJVpcY1lnksbLjGcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_11 : C (0x5000010000010400000000000000,0x2000000000000000000000492082092400040000100000000000000) :=
  ck 17 "FRXLE3DY8NpkuTNIzyaZV8mTk0ZcuSssZ5SzMss8M5pVJymc4acxqO5UasZnNwsrSY3jLSlc2DnOE6cpktnw5pFnKxHk8mWMvkzFY8PjLDHxLHnylkyylYfhxsqsqh14ptC+MPMOXE2TTx8aZGthpuTG5HI7MfJjWTTjMqzOSmPMyrkrHGnG40yXKZjzKnGmWcaaTlTmVHFrPJlYxznDk2U5YfizRdI4zrkbHJyZypY3JqU5ZS40vGqk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_12 : C (0x5000400020010400000000000000,0x2000000000000000000000000002092010040000100000000000000) :=
  ck 17 "XI5PI0q5plJpeKxy8jOSdMarktJoecPHi0XFjhtyjZjXwsuS4nSuFw1w1PFjPhtMmY0ueSzDZlLknSO8pk04pyspZ5MscY2fKSumeNNGcmLyh2ZynLjSNlVi0yy8ZOWxrjUmS4zo1LLxorsRnFs5OHjLT8ZZVMw2xU8ZU8aWHleHHGY8NkdLw4cn40nRyVZR2ZxMU3Ov"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_13 : C (0x5000400200010400000000000000,0x2000000000000000000000000002092010060000100000000000000) :=
  ck 20 "BKPMpmcaZkZzyZyOU2UdOTMZ5TFrlTR0jWjSy8pcnypYNjceQzlcWmY2TXKozuNGXGYzo0cuNPGLaVMytnJWnkqYa8J5yY2LOSflMWV0lWycZeVUZWcZY8WxOmLS41w2Yzlo3yMuJ2Tk0NxseMbZMHjyYnONlxYrL5SxkucOUzh8plkq+G0mcZY1w5U/JlmRnlNkcuLTYsyykvGmLOpyuM8h2aVJxzi05jMtjMPDuSmcNxZyM4rjuGcZxkznlHGsWlyZLlaHxlO5X"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_14 : C (0x5000400000010400000000000000,0x2000000000000000000000000002092010260000100000000000000) :=
  ck 19 "TKVxsoculJsbyo4mzKM+YdMxzyaUpeMzKzlNlTOUUvk8NkPk1g7Scsrgc4tHsS/KLZSqzJT5SHpyYbY1kpzPJYzjfI4dkOxsZtkY4c9JmizONPGjM4Wx4XM8ppitw2pHL8gbj2M0rLkZmyMucHOY2YN/KZWLGi3DG6cph2S4xmzZyjZjcV5E8YtnJOaNwthyWeM+UdI8NOmM8VjlXGk6nDmJOLenlTGclnKjw54Ww04bZsU5HlZVkXDy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_15 : C (0x85000080000010400000000000000,0x2000000000000000000000000002092410040000100000000000000) :=
  ck 21 "cyWTVDlkfxpWOUG1l0WPjlDOUteSqWcbGY1isrlck43E4zMr8mWVGmYfGp1jKZY3GbKVPDZxl4yclNlPGbB5YcfxpNiM+Sc5SdHIfiypjG3GZXyWLRo3KNspjXI5H4bDsbFapTaPDY42OVPGOhdGuNDdi+S0bkp0ZOotyo2slZZcqVxjWHvJjkqcWmcZ4sXHhxsZZMtlyqNnHkVsZoceU3JmMuUja3GUNtyNluLGzRyVizitWVScOvGplh3JpMrNlZyOMuNOUssZ4q2LXjUxbFK5yqUzGpNLzlFzJvGLk0xY/HGlv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_16 : C (0x80005000080080010400000000000000,0x2000000000000000000000000082092410040000100000000000000) :=
  ck 17 "UpplcsaVXGZyoeRdxhrlORtRjuXGop2NHyaNayqU5M8LS2VlMv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_17 : C (0x80005000080000010400000000000000,0x20000000000000000000000000820924100c0000100000000000000) :=
  ck 25 "M0ZyplnDZjYzPJjY041nGmaUnkw3DcxNcjl40xmcpZ0mHxmMt4mcqlTZlHc4VscaZseNJsx2M0acyrI2WcNpwtli2NKSzmzJNrJmcZrkZjcpZylcWblGzLxktjic3FTLmpMWzlNY01lk1i1KWbJsqcaxjuNU0mZxanJsVsnlScrGxZvGWkyNzHkzisnTjUps/JjWNlhtiOotnE48PI6XlJrI4uLHkzyZuUsacWWxGT25JcZY2TSbyVONcLOTKceYz8Zhyw8No8ri0w54wo/JaU2VjM8jN4yjpU+DxbB1lzxOYmLulKybkxzG5NJjpcrlQzmXK5TGwvJk2nMZk5mf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_18 : C (0x10000005000080000010400000000000000,0x2000000000000000000000080082092410040000100000000000000) :=
  ck 24 "BTGonol8WWR2HkcpxqTNjyNvDmVjONh0eUsV5TjLo1SmZNw2xmK5w6ciyzZNnlTSiy3FbKxsmTOMtlkxss8aTLYy2WVhdyWZVG1jRnDYtOYzkq2XC5nizRaxpyeJxNzymjZWVHlOM+UcyzFjkucmnGLOOPGbGNT4rSpzJOxS6cRbkrLLxljfEU2XFzKoms+LFc4xzJnRuQ8saS8XKjw4m2fGkXOUnRZVnllMyxsuWYsxpjsNlaXLIsbONHjXksjOcqi6ceNM0OLnGZyYuZUqWXf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_19 : C (0x2005000080000010400000000000000,0x2000000000000000000010080082092410040000100000000000000) :=
  ck 22 "MWo8KrSx2YZ3FjiOcsrsY5ljGy5NS6M8TOZymlWZYtTKozLlw2clWYs5yZlO5LB49HGZNZwXXlRqi2U8ZspHyo2nhslOTxjxpnk0ycjOOVVxo/ItZORXK5LJWXhlzDLjPlSsrGVk5Mz4lxnLJNHjcWM5KeXxY6TWMzlHSuNFdPFLORsUnx0NuOVFnkzMjZqM2lSTY3GbJfJaVylo2WWVNlS8aTLdlHMXKcbJmJsc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_20 : C (0x400005000080000010400000000000000,0x2000000000000000000010082082092410040000100000000000000) :=
  ck 21 "D0qjU8qOUnkcjbKPwzjYyuMcjlsWuScaWXOGscZjjfJUxzaVhk8nNkxuHLiypZWyyXG5K0xnJqllOxsZnEupI3TlM42N5TSzKpyxsmWM0o7GWXlcWlsmlmjMbhvGWMxsN5WH5MyZpxY5cNlLxlZllixuT5MrJlcmZZVwrOZlNlHLylqlZmWVJTbLlJyzOM5VyYuUzmXyTpaORsdhdOHMmVyNmcOTeNLRy4czMmo1xp4cyjY8kzcWOM8pv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_21 : C (0x5000080400010400000000000000,0x2000000000000000000010482082092410040000100000000000000) :=
  ck 20 "DZOG44szhsY8pOx8NWmOOHGzOG0XDNws2VuF0NsaNjNnyY5o04Os5Mqy8h1S42U43GFs4dGN4pnFZU5ZeNVi1yaLLMo24szHFzJnhnGmM+VTGNrLG3JZTk5WLSxZyalxq40syZT40pWPinTJyaf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_22 : C (0x5000080000010400000000000000,0x2000000000000000000010482082092410440000100000000000000) :=
  ck 17 "BKTY08NSnI7jTGw2eTGzPKpkc5LONGxjeTJwevKZVLK5SmPGnGPlHG4zQ5zDvGNM5Uxym05UZnGjsayZ4Vsyck1yNvJJyNw5o0rypY0O4vGlks4sxvlJzhsmw1Zyo5PFLjVlTcNmcXKWVGeMe8jOK5LMm5HMpZyJcqzjXGPg7DZzhZcjsqcqmXJmTR5o+JnGK7KVYbf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_23 : C (0x5000100400010400000000000000,0x2000000000000000000000000002092490040000100000000000000) :=
  ck 15 "zxqxUnY8WONOTh0cPG8Yy4suVHKNcNivyjjTizTKY7Kk2NyWN4nFbxlZZHRj2MdhdJvFlSk+UcljPJWyMuSz5KmXHKOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_24 : C (0x5000040400010400000000000000,0x2000000000000000000000000002092590040000100000000000000) :=
  ck 16 "DQ8R8JuY8mcMzmcOLWJN0qycqyN4ynHxoceRlPcqTOU6HUNrY0Zlyl5ScbI45f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_25 : C (0x5000200400010400000000000000,0x20000000000000000000000000020925d0040000100000000000000) :=
  ck 18 "U0sh6DzmGnFjO4bFY3MS5xeQ5jlkszyZTLlyWTymZWbk0jR8w5GubxkuRpmzhzKkyvFjuSo3kqszJzGfGNitJyjY7jNKnGyS8jiucVbFWK40fkxzI5nGTjcNWcjPGnIucbk0mqcZOV8Y1jR2SWXTksdJOxmclUuPC5jcpOlSZ+RzNQxvKjY8WNjeMcsamZU7KuMyXFlpU4rcmZpM5M5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_26 : C (0x5000000400010400000000000000,0x20000000000000000000000000020927d0040000100000000000000) :=
  ck 20 "CczSVMaPk5HFrhvFLjkdirjYlca8Yzk8pk4zLlJhvKo8rhy8akbMZsuLPI2mHTZSpnkZ3GhjzG2DzZPDHmUjm4aV2Kj4nMnHyqNTYrM4w7ZJnkstG0mWxqWcNk1WNwtMzk0qWeFsbGXynFOMsbjSdico/JmVjM5ReM+TMaslsmjOYczjY1PJlix41Rb4dDxo3FpTOKzjLOMbKh3jkzI58WlpN5SsxaclYzF4zFuVRssjuMvFizhs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_27 : C (0x5000000010010400000000000000,0x2000000000000000000000000002092490440000100000000000000) :=
  ck 18 "DGcaLOcWY5XJspsmNk1jHyGcOcaaY+MqyZwzWPjHMakx7xjinLibLkxpxWfDmFZTOeLEjdcw5jWWHNLO8pSsnknhXQ1uRnHGTjXGNg6yyeLLxNoeRsnPjGNxyWNG2T5GyZyOyHM8bDktmLfI1ok8ozxbKmUrDe4cOcmcnkTyyPGv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_28 : C (0x5000042000010400000000000000,0x2000000000000000000000000002092490450000100000000000000) :=
  ck 18 "BGdKjxpylqWTHirPJWk7KZYTPjJZnyjMPLK4tjMnDyZljLxnI+Jw7ZLMzFqZZymmNZnDWk5MnyfGqUyyZxOyWleRyZ5UKXlxskvDWN8VZOMx40syjnlRycp8ZMrKWcjky7GuTKcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_29 : C (0x5000002100010400000000000000,0x20000000000000000000000000020924d0450000100000000000000) :=
  ck 15 "NMmY5ZXJbE5jU8NM4o/GjGxlZZNibfE6ymWS4cPhyyx8MXi4yw8PDPjMcyjlmcZjONj40cWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_30 : C (0x5000102000010400000000000000,0x20000000000000000000000000020924d0550000100000000000000) :=
  ck 18 "FUrKsmnJrKOUOcuxJuI7jU4y8pplOVkxzOU2UW2Unwmh3jRrgdzFS+MsNjxGx58mizK40slNeLMHTi0uK55R2HFnHGVj4i8jZNlcw58aR2ZMsj0Z4snG4PFPDWWXlGOVxsW4rMaNnDY1ZVw6WWNcaaeGzLUWlYbsM6VyqlhyyjeeSo5ybLizJjcmVJfylmOZSrg3M5UabLOKNypwlzsZjrFOZPjMpyrGxkuVLyWNcS5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_31 : C (0x5000002000010400000000000000,0x20000000000000000000000000020925d0550000100000000000000) :=
  ck 17 "DMcZMeLyo2G7DqS4njWMjyWVyO4PJypxxlnxinM5RfKjOLMjnGblGXRmY3hsbhcVGwpi7w4vC3y5GxslsZxY0qdlcqqM1KxpcZY+LC7ZTKjxpZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_32 : C (0x5000000080010400000000000000,0x2000000000000000000000000002092492450000100000000000000) :=
  ck 19 "BSisblJk3lRlmV0fCZehbJNO5RPkk2xvGmjjDxeGzhxsq5TGXMmk5yqLL8jRstKWcaLcZWTOPJjZeVUbI3JZVjPONKcifGkPkzlcjjj8phso5PDyh5T4xeVF1G0HM7DyZ40mi8VjMj5NKzLxmUynmHPIzknkq4cTmM4bPGM9nFY0q4dLG4tiZnKOxuWMlOxneNTKcxpcarFqaPGZUeVLOSy0pxrPxhsmbh5YcyxOWNsmblMcwtmZGzj8NGS2M+DcPjNDY2Hk3LFpw1sk2SdG41kpWN0qfKlKM8VTyRtlcmeLiyzDl8pQ8eUdLnKYzj4lmylZcmTZLOMZpsy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_33 : C (0x5000000000010400000000000000,0x20000000000000000000000000020924924d0000100000000000000) :=
  ck 15 "OxSXD8jZKyfEdpGPJbKqZyMueHJlj4zC8Wck7weSlxnKWLNyOXDi+LFmzJqPKXicaTllyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_34 : C (0x5000100001040400000000000000,0x2000000000000000000000000002082000000010100000000000000) :=
  ck 14 "DchS7JOPjSob8mM5HYaYbHsymYae4wfMhucmhrjv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_35 : C (0x1005000000001040400000000000000,0x2000000000000000000000000002082100000010100000000000000) :=
  ck 10 "R0aOpMmXidRnDv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_36 : C (0x4000005000000001040400000000000000,0x2000000000000000000000001002082100000010100000000000000) :=
  ck 13 "yxVJlXlwbKeKxuDbB2T8NK8qOS2HONHFmRsvFjNj4dRi3JxmOXhZk3JK4PlxlpR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_37 : C (0x5000000001040400000000000000,0x2000000000000000000004001002082100000010100000000000000) :=
  ck 19 "NDsrKLS5VHRlcpuVDw5l8VlG4cNnizSzhbwuJ2KtxliPSaNNqcNHZLNnFZmVmUpvinE6NWUtyTlZ5UxjOVOMzxvGNGljw2YuTLwtnkbDU5WVxicnJ54FZ8TbjJlOZXJsbGPIqek6M5xhofDcclnjMnOVGTYvJnyTZNhx2HUnG8ZMrWSzjZTJNyfxmVEHuHcHnGqWU2Vl4ynI4nMZ8qPIsvhcSvC1uVDZXMyHaWYrNjwzDceGPOPiswy2SPlY0Y2SfB+TOHPGh0M5R8Z5FWXG4w8xjw2LjT8NE4+GcOx5MsbGZ8WkZPGXlJy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_38 : C (0x5010000100040400000000000000,0x2000000000000000000000000002082000001010100000000000000) :=
  ck 17 "SzQ3GyofGkuHOGXZSlyNxWPDuUbLLlGmxnJvFmTJcitjeUs5NMqjPLjMqyVaSbzGY2j40yY8qi4s/JU6WNjJszMpTm4rGxaTy5HJN8kzGTmFxa8PjHJWOlci7LkZWcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_39 : C (0x5000000500040400000000000000,0x2000000000000000000000000002092000001010100000000000000) :=
  ck 19 "RPLMi5TKLktlM4w/DZOHHNhzONHnjKPGM8OOMafKlWYd8h4zlOVlJjPJZ4bDyR5ivEWy4eXlPGTmVGyORsq41PlUmNcRxbyH40rDmjy8ZYrSnDZkO8iuxo+Dck5cWYz8ZYNNmHZR8WHXIcfJbJhzlbkxuTMpsw5Lcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_40 : C (0x5000000110040400000000000000,0x2000000000000000000000000002092000401010100000000000000) :=
  ck 14 "FSTjLKWMnzE7keMYbfINeHjkcWypYxm84crGco8fKmKdlRyuMszP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_41 : C (0x5000000100040400000000000000,0x2000000000000000000000000002092000411010100000000000000) :=
  ck 20 "BbB5Nj1FjxsUcxrjHLypM2LR8jmipxnJukrLk5I10eMs8MOHdkaxsWTlH5LJyPjHDnFjPGfGiplPhsY7iyNxyNlZTPymVmTNlKcydkplbHlGPGnkuDxO0WfDZR0mXGOR5ymN4sbGcpS5mHHsNZk4+GyNh4TycO54ccamPGyjuMtMccmaTYvDrDYOcxnlMmcpTb8ppMXZVMxyPlSymxmRy4y8pmXlMcLlk8YXZk0bJ8aknlSsnGrOUzyOj40yyM5RzOcmGzjKybFnxpMyTGvlGsyNm+Uk4nxpVjM8TobOLhzKcO5VYm1I7xjjcjHo0flCyvKmWMpPGj8pf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_42 : C (0x5001000000040400000000000000,0x2000000000000000000000000002082000101010100000000000000) :=
  ck 23 "BjxG8M5Y3JoynMH4shz5LjF04ssotUnhx8lHSzKk0uckw+ZynxFdkx5GTadFbhzXixZlzxY0eVYscaVOOOK1HyZRuHG8WeLGcjLljXQbsk5WI8+UPC1uVSyqYtsabGjHyozG4y2UxtxlYbeLKmyOLhV5Mm4lcrFvEuR5DjjcniOx8WG3B5lMbks4yHa5TiVscZVfiY8OlcbLI7kmNxrCs40eUsmbwsnj8lo0eOJx0qUz4Uuk5WLHLKZZ8lPhcNsvGD5GWPFZXli0h8M7D8jkXUaN4HdlSJ5yo+Q8VZcspHR4vCzjaMZPOTLcqONVf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_43 : C (0x5000000010040401000000000000,0x2000000000000000000000000002083000101010100000000000000) :=
  ck 10 "M8llYuVkfDh40yw540bFpyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_44 : C (0x5000000400040401000000000000,0x2000000000000000000000000002083000111010100000000000000) :=
  ck 18 "bJyo7GNkxx8WNlJG/Jpk2NjUbPGMbjSpNxrKVnjTySdjJ45KPKTj40WSz4m3GWZh0l4aybjUx5J0pWcWPizFrGnSjcUtjLhzOXDpLOVTPGT40TsTuTLFk3GZxmG5ZkrZTGVXyp8jYcyGbZVeKotL0lidj4cwdLk7kpsbLJqzFjxpWXhysYtxnDlv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_45 : C (0x5000000000040401000000000000,0x2000000000000000000000000002083000511010100000000000000) :=
  ck 18 "SlD8NTjKyLPG4qYfDrE7KkbYy5J8Y6mNJuHMLnh8lRpWjeNHLlTDpnKWfymjE8bGqyblNGPRpZniqmOXE4rI+ZjY1leMyqcnKlw0zjOLHJOcavFlSuLkeLMc41K3Fh4tlMmyZ/KZUOjPhcuI2TZScvhybB5R5cjaYXjkycyvypNKeGyOlXFU2NM43Jh05ky5UzM+MpTmR8ky42TS8aNnEtuTLGw8mxco2HO40jcwuljJvGMvKTFuSrZNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_46 : C (0x5100000000040400000000000000,0x2000000000000000000000000002083000101010101000000000000) :=
  ck 20 "HGGPjG4cs8lStDY1Z5SyuVHJrK5Ua4w5UccvFUxy5Sy41Kx8WL8NlMrB1jxHZUWzjYt4myco3EXvGVh2B3jMtFkeNxlNnksVx4azGXJZMpjeOVI5jeNLHxjD5fIPR5LG5I8Zyh6Ks+JxPJZpzGZlK8J1myLZidY8VjZlYjGzysktluTJsjYfinJyo5+LK1GY4fFktkqmxuWNUmdsOaGtPJhy404spjPKw2fkcbE6NMymZ5Tkpn8MY2Y2Hw5i3DnGpRyric0mypp5MuMysPFi3PlLGlXGTPKxqORtHxjv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_47 : C (0x5000000000040400010000000000,0x2000000000000000000000000002183000101010101000000000000) :=
  ck 20 "FUacI+FnRl7GWxhxZ4XyU4xwp54ajY1eNJxxl8mDzOUpO5RLnMos8aXGM6Lk4uNKpyp0rypRppxaz4xlnKaJ4+MZw3Jklc4cryZnjLGsZnMw6aTkzhfDmWM8kszlRzOXKbwuZR4pW0g9h0x8acWnjGyjybKiy8Y1hzHxONuNTDbI5PKOfKlZZYxs5kml40ac4yOzJZk415DyclZ4Hk3jDzKLK8Ueh7KWNZkT0ryaKysNvlGxnMjpMyWXGfGZMeR3kzFmpXE8aKy+NTHP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_48 : C (0x1005000000000040400000000000000,0x2000000000000000000000000002183000101010101010000000000) :=
  ck 17 "NUlh6UbkzHyZOKcfJHhsyozXMjeLJZzxqmSPxZyqWLLG4yYrxj4XJWD1ysOrGkTuNeGcTcaVcOZiecchl+TLyhjyK2ZXhnFm4pxsjcOLlTxcY2VHkx4z4a0qiPlcsOK3g1xZVwsbwuTWSsw8/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_49 : C (0x100005000000000040400000100000000,0x2000000000000000000000001002183000101010101010000000000) :=
  ck 16 "BtKwnLi4cccdxjllSvJOjEXjxw2eNCvQr4xY18aOM04tLKjeKl8jZTjio1cO4ZZy3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_50 : C (0x1000000005000000000040400000100000000,0x2000000000000000000000101002183000101010101010000000000) :=
  ck 18 "yocdspqpZHOTM4PcNGXicZw7h8Stk6LI+GbYZ0vGKlx6ScjaU8VqHci+NE4+QzjcPDjyNWHZPGLHOUz4I7yxlyXyZLM4tKccj40qyzkOsqcaWNuNDxo5Y2MbPGHM5NlXyaHThWzFZ0luFyOG8ZaOU+VKZjHjyTZS4ZzkvI8Nf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_51 : C (0x5000000000040400000100000000,0x2000000000000000001000101002183000101010101010000000000) :=
  ck 21 "yZwtYcXI/KclM4pzxhsuMzKVWYqcrysY+GtGZ5VxjlKysNmVx5HFZzkyyrJXONMrGx8Gczi5ULeNKbinYxbDxHxpmNOYx+MY4sbOyi8vGRNwePDOK3g8qRvjMZysPymOOUzGVzkbHKZcVZM8eG05FzhlUucaKzkxcuS5M8WY2U4bK4bPJHmPwy2g9jOSY8OONZoqyfE5l5FYrjHhnck4rckY8lbl4zKM8Wo8phx7GjRnOLxlHjxD6M5TWMjmywbk5+HSXGRyOcZ5MqxnGY5Plw4dix/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_52 : C (0x5000000000040400000000000000,0x2000000000000000000000001002183000101010101010100000000) :=
  ck 16 "tD0VxpjhvGlJzkxsthasH4PGSzmU3yDycZjeTF4eTLGM4+VclOTk4o8rjLDpypyNpXlMbMmpXGZXJxmfDljTOkWPJy4xzHDqXKZLlOkxnK/I4w64dg8bYxssl4rFmWcXJXijw8f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_53 : C (0x5000100400100400000000000000,0x2000000000000000000000000002082000000050100000000000000) :=
  ck 15 "DKw5WcoejHhOcTlMvlKdB7Dk4swzs8U5j8YzxahZw7Dk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_54 : C (0x5000100000100400000000000000,0x2000000000000000000000000002082000400050100000000000000) :=
  ck 19 "ZbKVjNjjYyOc5RnyZYcp8pljY4yNxxeVGwuUtjhdyllxJzjeLGzUYnJnhbjZcTGcmW5S5Xg5NPDzwdakazGp5McqM7OZUbKZPB5nGjlWQ8uUy2JzcoxW4sPjRz4U5lxZcYucY2jPyOi1lUjHw8Yc55Jpjxoy4rZMrxsTjknHI7GnxjKs4w5dDnxoxueDaLjyZYW2NTxmXyFsuYsZw8qjI13jJjFmXFzxosrx40xpYtlPlKQ9c4sOU8NOZ8ljhuM0cseUaypXCti2Lhs4zMsjbxZjLjORzSeV4YsrlXKHHuTMjtENtjnJWMtEuuSNbI2V8Tqf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_55 : C (0x5000400001100400000000000000,0x2000000000000000000000000002082100000050100000000000000) :=
  ck 17 "BMxyWZUzxhzjcqTkuF5clmTscmSx5XJZlLF5hxyy8ZjijyyTOXkbMqnKllLLOLL4mMbaU0muTymVOVM5k8WaTRnZeMrGoXyZTnKaYacbjOHfFpNjZSzKk6LOVWM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_56 : C (0x5100400000100400000000000000,0x2000000000000000000000000002082100001050100000000000000) :=
  ck 14 "Q7JrFmTw2UXSuNYxhtHw/FOixh9xOHKV4bLC/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_57 : C (0x5001400000100400000000000000,0x2000000000000000000000000002182100001050100000000000000) :=
  ck 14 "kycV4fGYdjHlD8ZYzS5TKPknFdUbHxmHKl5UZ5Uo/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_58 : C (0x100005000400000100400000000000000,0x2000000000000000000000000002183100001050100000000000000) :=
  ck 18 "spjwHbY8spkeLxZjZjQ3Ma8OZOGnHlIX5TMpS88k4nKZw7kmcTsmVi3jLKjXGUPK+KyynyYtZNMlyVkvk00OyOPIuU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_59 : C (0x10000005000400000100400000000000000,0x2000000000000000000000100002183100001050100000000000000) :=
  ck 19 "xrGWRsbizybB4zNlTGeMrjkanlI8ZOaLcpaVmVcmZZGyfyjG6aUnKpjzGM5TjJ8WXZVYcZsaZV8GeVTG5DjcnieRsnKOsPGlLnJVyJpzcNa4cxw3GjjjTk8ljMm40qPj4xxTsTjcmPKbyZK5Gyp4zFmcnh0bD5Umj0eM5TDZdGrDnLjUyOnC6Mj8krK4bJscbyVh4dweMmcXuGxpMdwePw5NkdGlsnlJPGxl4zYbKpY08OOZMuTJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_60 : C (0x5000400000100400000000000000,0x2000000000000000000010100002183100001050100000000000000) :=
  ck 17 "LKyPJkrZXLKo4dk8o2J4HeMzI8ou5D5LJPlI2eHNLKU8llJ3GRunGUw7kbY08S5S5ksM54cvKVNmU5WTSXkvksycxjxllKbOMlzOHhnyWTOWaHcHpRnScq5RuGycbGfDOU41f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_61 : C (0x5011000000100400000000000000,0x2000000000000000000000000002082500000050100000000000000) :=
  ck 18 "BTSMczjRnbKYq42MbOMfGHjHNkyTeRs1iZ8OONyOHOTMOZXKZFtxypeMm5MObw5VljLMmcTOM+kcY5jcmeTKcmlyKuNjiz8YzUNsZPjMWXI6XipyY2PFs4zcR5VTKXHkcxYxvMoN/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_62 : C (0x5010000000100400000000000000,0x2000000000000000000000000002083500000050100000000000000) :=
  ck 17 "BDjLlHlPGTJjeMxrMZzGfIZybGeUPxY4PknGzRuGkeS4vLGUd5HSpLcoys4suRyyfMVjJmeU2Cnw4rxn8k4bZLOGseUyxleDk8VpxlyaWGxyWO5TK+FmxsaZlcR4p58jlMxcblS4keY+GZ0mbIbYW3G8aKc5HFj5K4zJYcuF4rLxsTpGfKXkzJxitM5JdkbMZ8WLkNnxWTLGm4x/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_63 : C (0x5000040400100400000000000000,0x2000000000000000000000000002092500000050100000000000000) :=
  ck 13 "C7SMfGHjgvIz4cyzxmLG8YqHLHzjyWUmnkmbkPFnJv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_64 : C (0x5000200400100400000000000000,0x2000000000000000000000000002092540000050100000000000000) :=
  ck 16 "0DzHHFqJ3g7I8VjwtRui/JaTF4XHGzlHJ4lycpPKnw6YdHh5KcrFmOU8OVkz5JayTWM3FaTHw65LE3kxvI5WTkaXLizMZcpyjkzlPIuG4x8aZTnhysG2Vy5HJsN5KOc0lG5yw6PP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_65 : C (0x5000000400100400000000000000,0x2000000000000000000000000002092740000050100000000000000) :=
  ck 20 "EccpmxWNxOZNF8RbGPF4PjKPHkZzkp0ZxccmeMZx8qZFzJY+Uchx+Ux0pZyk28WZLLOE+VcaY2UVk9Djj5MjsllbKcmSZniyrlxqMbY06NFyspZPRpxnxk4Ns2xWRL5OQ7G/GYxnI+RxmTlk8jk5cNljkxW8jVnGVlGpfyjLY5LFlcrhnKlG4bI3xw6jGw3lTHFxh/hpTxmMuZGPLxY2GclXxjK4sYr2NL4Y8szGOOR7GmHTitf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_66 : C (0x5000080000100400000000000000,0x2000000000000000000000000002092500400050100000000000000) :=
  ck 19 "FUbKVqXJk2Q7lUsjnK5SssTmVRrjeMmyNsVqYfKji5OSWZ+HSjZkXPDLYsrJtoVnZJxzxkbG/GpTSTnGeVDxY3ixmThzxrI25SyvIsWcZ4bJsM5M5wbHhs+HUyOVpNjVxTmNuQ3IXzg5ssyNaxmWY3Jo4ePyWMbHFjsm5ULPI2bE1sjk5Li00s+F0XC7FxmXlUTieZjZGdFK+VSxfhXDsOjRs3Di8lbJWWWTI1xxnyTlizoy8hfweHkwzyWyTozHMl4+OMpxWpyJzhx+NKmRuHyTizY8ZmeVUyNi8Y5htnDljyjY2M5jLjK7JjYrJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_67 : C (0x5000042000100400000000000000,0x2000000000000000000000000002092580400050100000000000000) :=
  ck 14 "TRqNJjcj4x8Y0eYeTLG0TsqPZF0bI5VcmS5y8WKbGY3h1LHkZw3LyYw7KM55Uv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_68 : C (0x5004002000100400000000000000,0x20000000000000000000000000020925c0400050100000000000000) :=
  ck 16 "1HEsVl4mc4cVy4jsbHxlqRY+DZyw/DNmKxVl8VjE+UzD40K5zE5TlPxpG4zLJ5UbKR3jJPKnOGVjyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_69 : C (0x5000002000100400000000000000,0x20000000000000000000000000020965c0400050100000000000000) :=
  ck 19 "Lxpi3KxpRuGqR9yomy4zOTONMTnFbFWYsOfGYXuLHI4rxjJ5OXyKyrYrOTk5HKo+HKNycpj0OMzmSysxpn5Uchy5SeTXiT0ZPDN5MjOclTkPXD8JPSVlPozFsjo7KY54j0axim4Zw8q8lmlGczZTLGynGti0fFjmMbZHJ5TLZlMaOaXJniYucbGnjLKfiyajWcjR48Zh2Sd5TDjLkrjxmSxxblHJzlSanwXkNeM5GsbPGjG2Nk1lWXGZYbZuTHMqi1lJctJo1lnG8WYx1xYbYrLlxh46R1ji1Mw88mNaQ8zlS/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_70 : C (0x5000000000100400000000000000,0x2000000000000000000000000002092582400050100000000000000) :=
  ck 19 "Y3BxzjZTxw8WKceUjbcNjZHMrjlwWbMM5bKOi8J2wzuGZw4+NJw42cONHXijbFo3DK5cV8jOOZKdDLxqN4ss0o8nGXGuM0nix0bKTljc4RzlclnIewbpjZPhPFk3FjTKePJoxn4zI8wcH8ylo0Yfg8Zcnhyx/Iq4uGeRyVnDLJ0PuJyMrmNlcY0VlE+Stx5UNnl4Y48cZcaY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_71 : C (0x5000500001000400000000000000,0x2000000000000000000000000002082000000150100000000000000) :=
  ck 17 "EOysmZLlxmck4eHGynkc8WOk1ZZSqS8OTG4czjStyeMaM8xk/GaMbFnlNHJlclT4THmcmNxWMz5KWynDjk2Y8qPyZKuK0Z5K4WyqZSfKjPJFnlSvGsZOZNMlrlWMflI8spZG3lLGTxmZGynOGeLNyjOOMvGMeRzkzyU5GxnMpPjSs5M/GWUeMyybjGM2S2WTJZfGWMsa7jRjOw2KtjylmWU3hWwX3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_72 : C (0x5000100001000400000000000000,0x2000000000000000000000000002082400000150100000000000000) :=
  ck 19 "RsmJeNllM5MncXGWizNKY/JGtOMuLks0ZTxOZPjTGsHbI6G8ZO4lM7M4zHKmcpky4tJzynxizlTQ6jPGjJeV4OMvFxrhsjmUbymU4zSzyY5NZkzyWeSOcrMpHkexpmVMzxYtkueJxXRnFZNyN8mZKzZSscayLY1k8VZUzaRsL3lFxyphtibKfDZkdOTXJiz5RlylwzjyK85Eod4uPGaU3JONibjfGNi2LlK0mnB7KxqOUeeDyTbMiy8aPJwdlh3lJ0PI1jykZzjXKVl5TC45w6f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_73 : C (0x1005000400001000400000000000000,0x2000000000000000000000000002082100000150100000000000000) :=
  ck 18 "MxmPJYzxqYdWXFWVYrYvDaOHF4aWzkpbGrhcYuLVyLyTkbkld5HGwrsPI5ji5V8NlHVU5Kl5Gyso+MbEuxGysrHLlJx5LLHxmK2NeTMlLnxkVY5MzjYnPJlJn4mIvKsazktM8pWVTGeN5JmWZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_74 : C (0x4000005000400001000400000000000000,0x2000000000000000000000001002082100000150100000000000000) :=
  ck 18 "azI6lNOMrFl8WVibRMuceUZybGbGnjMyjM8p8OMsXHirKl5UsZWVyXkcsOcp4llHxzGylYsvisOlbKkuJzGX8LaqTGzizFnLjY2U0xptk0OldByzxo5uGcnJTlxjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_75 : C (0x100000000000000005000400001000400000000000000,0x2000000000000000000004001002082100000150100000000000000) :=
  ck 19 "BRymnFjDZnkcVMrjclh3krGVw2eSspjZj5RtKPKovylHkxysk8N5UmY8i3DY7lKi2ZPicawc6ycOrKY8aaYZnXxpKPI8LZWJXK+D0lK5U+IvJpZk3iK7Edl8jLFxrjTJsuVI3HjLC8Xisqxj0Zk3Dj8qpU4w5pXlLMWOGnsrKW4O1JzJlwbnHDuNTSjM2NHPFZLlxZ4tGTxWdHKqUXOSmxuM1DZ8mM1krR5UWXI8vKLLljF5MfFkto0bZM0Oxp4Y8cdhzG3JVmYPlv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_76 : C (0x5000400001000400000000000000,0x2000000000100000000004001002082100000150100000000000000) :=
  ck 19 "HFxbJisbcJx6Q6VdK8VqOU5THKN5LDbI6XjLLiNlcY8OZlTyOD2RzxTLjZ5SxmVymcU04zjRsfjUOcrJqTHncY5ZLB54y0WSs7Rji02LcqeTGOLyJ5nkcji8Z2Qs9JjMy8jY8R5TbxY4zMyM5eKYbOG4s3K4Z0oujT5HHDXFjM/KmWF0HnkysrGsWjZxlXFXlJN0qjGxsZnh0prlMn4zGxlZcssWqlnDYy5xWVH4nLI7JSY2eSbyOcHyZR5MfJohux5G0cOuTGPG4sox6yN4cbyLYas6xVkZ40WcluSyccbjJy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_77 : C (0x5000010005000400000000000000,0x2000000000000000000000000002082500000150100000000000000) :=
  ck 17 "xrMsqljVkxxqT8h2sljM41lM5NM3E5jHjljRbYWzGRuyG7DnkjsM8qbwuMbjNJLeUy0saeGsZxjVnDnlRsfGDzGNmTxlyk7Gp5DWXKZwrG2LcpcZuRnGyZTrkpch58R4uOmOUysnB2eNUcOTnJZyNw445MvKOeMrLGxjmNLykzYxz5Fxh8lao/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_78 : C (0x5000010001004400000000000000,0x2000000000000000000000000002082500004150100000000000000) :=
  ck 16 "Ircpk8aQ+XI7GmTUVmHyi43hOZx5DjxY+IW8x8Y5k0p5YyxTxVeMdHjMspyrjHMw58mZYtjMsymXKVyNh7g8psotOTWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_79 : C (0x5000030001000400000000000000,0x2000000000000000000000000002082500004154100000000000000) :=
  ck 17 "JzMmcmNTnDZY7IxtpTLw0uOGuk8WGVuUxs3KpaTTKceGzMmOycjaOS+TJmLnNjDOYs8PDh4/C0uMzGcuZS0H4cYzyM8ZmXhw42N4bTSsjlTyjymLj8jOpRsbJmjyZyZO5TSxXhYz04xi6MzzyOkxZw1sjwtbFpl5HHHibKc5MlyqN3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_80 : C (0x5000010001000400000000000000,0x2000000000000000000000000002082520004154100000000000000) :=
  ck 19 "CWZNwzh5M8G5SbDx5cHbJHHlSXONE2zFZ6Kxw42cjMOzDeNlcjmLktOLMxW/GoZseToxPhzUw4qflHJ5Dw6WPHGVypuB8sNmTjxmcT4ayli5TylHxH4mmUeGyjy7KNZXKkzZDnizH8k0clyYzlxTJ6M8qh3JmVOVFsuSnM+TIzlTjM8mNwzk+Kw5cOTjOU+TJcmR4vGimVzllymxSulS2UsauXJY5YbZTF8kltuTQrljTyJ5uGyWWSzg9xktjNmXC40eJ2VjI8avGOS5Y/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_81 : C (0x5000002005000400000000000000,0x2000000000000000000000000002082510000150100000000000000) :=
  ck 15 "UWVwvGMycfKhxXjkuHHDcZxrxlWVGPJ7KZkZyNN4cbxpTJNnjLKK3HGXHySXmTE+Ryo0sZsbyY8m4xylcY3FOK0rk8Y5RuLM5GsXxiuU2Kcsm/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_82 : C (0x5000002021000400000000000000,0x2000000000000000000000000002082510004150100000000000000) :=
  ck 15 "GsZS8jlZPKDxL8Q7ikrcmecS5KcWY55Ezjw3jSlUbOLyOi8aLfFotlGlnJY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_83 : C (0x5000002101000400000000000000,0x2000000000000000000000000002082510024150100000000000000) :=
  ck 15 "NHMOPMLkzLyYsjx5NMmNxaeLGlNtGS/JozF5K4zMuSpxnKbKnC/FZlh4yVzGNhz3GpSxuIvONHK5Dyh23"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_84 : C (0x5000002001000400000000000000,0x2000000000000000000000000002082510124150100000000000000) :=
  ck 21 "RMlWuVxkanGWeLPKYzOM3I5mlLijzk0zxo1GZcy40Y2XGZidw6OcYz5NJypZy8phwvIZ2OS3Cti8os4s0eWXJo2RzuVSmnFnJlOLTM8aWY408mcOl4HnKWXJlyYenk0ZbGlxqY2NUfFYzOUsvKpTkzjVi8lG43i0bFM5ONsjmM8YcbjcjVleHLB7KVyjZHY08qh5S8psR48Y4NnZFysvxYblissTaUzG4fGOScOeNSNyvIdmTYeHOS0sy+LNJF6KqexmZLM5ORzlN4LpTjwnOM2HGk/JM5SzKuKz5GsmTrKVOSlxxuLYc7Jji5NYcuMrHsYp04c0VrGXG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_85 : C (0x5000000401000400000000000000,0x2000000000000000000000000002082512000150100000000000000) :=
  ck 20 "BJxjZUm5TJxw5VcZ8mNkTxw/FNKukyw7yos5UsaboVynJlk+MbMsTpmVZkZ43FOayONk+VFi5TxLnIdoWfI5GvlKPI5zDqjHxLmlI+NMPyY8YblaVNG5TKcrjPhnHDHh8qTKfxphw48l41GsNoz4syTjmcajZG48qLO5GU5TxOmHHxpOVHks/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_86 : C (0x5010020001000400000000000000,0x2000000000000000000000000002082512400150100000000000000) :=
  ck 19 "Msk48Oxh5sOcZY41xaNlTKeUxZxxmeUnFnGWMd8qZHOM1Mq4bZMxZ4dJxsxuUWZxso3ykrk5GZzONlTjKnJniZsbROXGzKli3jNG0yaKs8TkquTTPlGmLWMryZpTyWY1k0Y/GNl5LFrLKZo1cpmHNxjOOTJnNxj8OpVLjKdR4x05UeQ3MbGXyTmUaysU7kzJpw55C+SyPJaVcZmLmcZpWXKlh+I8jYrOTOyZKfBc4w85Jy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_87 : C (0x5010000001000400000000000000,0x2000000000000000000000000002082532400150100000000000000) :=
  ck 16 "Y2MnMPgq48qk3EdjGrjcjNlHhst8aSzi0PF2JzYizPGPKlksWZx/KlpNhl0Y05cpZeVFZZ4yheVcpnGOZZeTFGvJOMuZkbMrw0zko3hsd5TI3KJw5/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_88 : C (0x5000000001000400000000000000,0x2000000000000000000000000002092512400150100000000000000) :=
  ck 20 "UzJxo2kXcpjHMZnjg6jymLPxHGTM8bGeNJ8TI9CzqRuMysbxskfhzHJh8eMbRyj5SZS42UsaU6T5I5/KZmMlV40uG2NUOSeymNyXhy4mccmnlU1GbDjlRuXDlo0p5HxbjHKxnGYxsjZynLjI6lco5l4rLKouX4yjM5K4tcYPZPGlZXyUszjFm5MbSZHY+RobG2Rp2NOMpce4wznMjOZPGYXORw7JHyr5HRjoPlcaKbRwfg+U8kcPlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_89 : C (0x5004000010000400000000000000,0x2000000000000000000000000002082000001150100000000000000) :=
  ck 20 "BKymdI8qNJ0W5UynKmybjTcYXjHOLHYzk00ZnLlK8OVpJzjTHDyZqeUM5Zw5LnMp5Rjhx8rIz4nKalGxmx5Gw7DeHymR0uLNOSzHwuWWTMsPknM8pYeRxXjPyk5UuLF5izhzLLGY54zLMeGbJs4xZdJjTnKDzcqWUeLXwW2MG8yxo3GsuGzHI2Y8cj5MWcYzcXyFNkfK5SPHJekZ5FnGJuRy9Dhvg8M55DsTLp4zMZjyi5jjNyjsZY0c+MNrGR8o0vIfBtj8YUvFLhx8OkrYz4XB2PGlxxwtGrj5Dasqyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_90 : C (0x5010000010000401000000000000,0x2000000000000000000000000002086000001150100000000000000) :=
  ck 15 "zDHlcpw2RjzjxpjSpdOSyVsXYtPJmlWTLGxlsmM2nlU5MVbyThzDlyfC5Kzgty4ysY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_91 : C (0x5010000010000400000000000000,0x2000000000000000000000000002086000001150101000000000000) :=
  ck 19 "0NLllypYzRT8B+Mp5jJ4OTyjfKVGO4dGzymNpVLlUZlyWHnJnJWZS+DxjWGc/JlMuK5UeUsPOVMZnlUmuVMxweOUXyjylZinR2Rcs4yyVwuU/KYxyjlbkjcsniN0svjMcxyyjI9PJh3B1HiydE48HleTDPymmmTkdTOU4VcLzlRpmfKkeMzFrliqXRXmMw54sWz4dJZYxzksqLyl8DzocbjHHDnKrxmLFbKPk05xHmODxwvizGOylnOSsvyjHOHM4zGcbkcWG8jMpa5U5VTsZjmSuSs5yTL4tSWPGoznJrlNKjckuMuRo3LjGnNwuNkzxUO42Rh84cXf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_92 : C (0x5040010010000400000000000000,0x2000000000000000000000000002096000001150100000000000000) :=
  ck 18 "CsysxjaJ5cOOcHLo8WNOZUXkw8jZy5OUyN0YbsTVkzjR+SljyjyV5Uo8sVxlvIzkc5My5SyZwz4wdxzhymxylZxjcfKh41I7kmcrhbJXGmHGXyOT8ZhPI0540s4ZyZjNnGxnkaxnGPDnizRvDmNWNkVnhzkcmyeTRrGMfjP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_93 : C (0x5040000010000401000000000000,0x2000000000000000000000000002096010001150100000000000000) :=
  ck 17 "BSsNxplY2JcnKXxlUs5h4zaMmXlSXHxpOjYybF2UeHFhuyuLGcqeYw5xZcmWcOVkZ3ksccPGmYO/KOGyxeRyw6NyxpjG3kaSlxuY3kmOHxY4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_94 : C (0x5040000010000400000000000000,0x2000000000000000000000000002096010001150101000000000000) :=
  ck 20 "ScbKk2aMOPHjHLyox40vDmUZ5HjWM4zTCrLcWOkzymO4srJyqcycmMePlMMX8kzY1KjyNZyyW5Ms4bLSuNRrJnFpUbHjLHlxlk5nhylysalpOw0nyeTJVyw0XleTSOyOLYzQrPypSyeSWN3GZkyN4zlKcw64tGYtxpyY/FThseRPKzksVm/JKy4ym5EbOGtK4acZx+VMnDj5JYzHPGOMxnKZ+LFnGDPciZ8ONWSXZHNPFZTMuJ2VJeMZuNGXC5Ol/BuNjYWeHD0aLTlkx+MtLGUvkji8bKF5cZOMfGJ2RNsrHh8OVh4Pf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_95 : C (0x5001000010004400000000000000,0x20000000000000000000000000020d6000001150100000000000000) :=
  ck 14 "TGsaw6NXJZiZM/GlslWknGPhbGdyLlUuXIzOOMY3ktE2XjJw6WeFxkdh+SckufFZY0ypW5hxxsZcobf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_96 : C (0x5001000010000410000000000000,0x20000000000000000000000000020d6000001154100000000000000) :=
  ck 20 "DknhtynLDmTNJk55UxqVnCbamXSaUx64xyZdPEaj4xqymWTPGLyo54zQ5w6XKbkzJmZzwxml4nXIc5Yh7DU25NUqPGuNKxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_97 : C (0x5001000010000400000000000000,0x20000000000000000000000000020d6000001154110000000000000) :=
  ck 19 "0qxsZodkPSuVS2VjUmcWPGHH8pUuWLYcbjUysmcrGPjRaVnHCzixnOS8qV8o4s5i4mPGXibOVLKanwzYeSuVPKZUazJZjeVjKyxxsafGLjlTMso1k55LKzMak8Z5LLSXG4yzjMNOZhynDxvFSejNxOLyUbk4zeTMY8jZyOK7Gk2MblPI0eHDch+ZXxpWOlUWaNZw5s4nGFjnxNh5LPDNho/jSzJpOXKobky4/KoXM42WGxxzlOMeRljPGjkfksxrGWLZWUW9itKTZMa8pTOTSUuNybxljwvjMY8Zix8MnZmGLnxTjWVKs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_98 : C (0x5000800010000400000000000000,0x20000000000000000000000000020d7000001150100000000000000) :=
  ck 20 "DScyqNlNG8RuHkqdjw5yqGPZMJzY58jZUm0orjK+MVNtiluHRuRw7I5ZyxlxjSthnFlXhaXG8PFYcyPPlSsyqmMtyZcg8w+vDljLK4zktFjYbTcWVLuGSvGyllw6HHNmXi0mrJNpsnxWlZlkdE5njJxeGyhncm4yPK4bShy5PxjqRh8lyjY08ZeRycaeRjcxpcnGsSei+HLGyljmMnxmnFlYeHXC5RzGeM/KYnjNMmcYvLkxmlKfGmMuPMjOOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_99 : C (0x5100000010000400000000000000,0x20000000000000000000000000020d7800001150100000000000000) :=
  ck 20 "BQ7MksOeFl1hxmcpS2TXC2yqqS2VvJo41OSSvlGlLlh1ynKpbB28ZZGZyXkeMM5ozxNpU5TLyo4+GjWJY5Ms5yyKnfDjkp5TZPGNoros5VGNuJmeVGcZjb8LYeOUZzHlM2JZyZPhnMaLcacTRtnhtw1mWG2C7DWxZ5MxXJnK4xzGjo2PJ5TGacOnjMVymYt5RmycZU6K08qNoekxc8mOGbJw5j5KbK+DpsZjjDclnyYtkdkys5LGY7JnxpkvlKo2Gl3GaYpy8k0uWYs5TGN+VMmMbnJMlfDM4PjLJn5I8rIzyKzicvGZPKlJ0jsbk0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_100 : C (0x5008000010000400000000000000,0x20000000000000000000000000021d7800001150100000000000000) :=
  ck 19 "VDmMbRxk7wxuKXkcjY5L4xnKHjeC4tzGsqWUr8qlLORWVdhxMfjKcW4nKmyrGHvJmNjMcaNjKzOKtyqPKaR+MyspM4c5R+TKN4dRlyNhdi0Z4ys5I7HxqaHTEflsaTlhuL8h4eKymfKWHY1lJplHcZjTcsjyZpNMuR5XIp+LLJY5yjXFFuRcTdxD5HS5Pi0rC2cKcPkl3GWSnlFs3ijcUyeOXJZjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_101 : C (0x5000000010000400000000000000,0x20000000000000000000000000021df800001150100000000000000) :=
  ck 19 "Eyxcyo4bOSssbcYxuDzJmPDnsqHOLLI+MZ2NG8OM2SU5lsclmeYLYzxcZl8YnHZLlTFsVlxTqXiVbBuxK5WeRbGWZMuS1MvJpZK1jHM8o2iqw+WLHxoZPGeJZx5S4nfKmhR5sqw3GZWPimcxsYfyUnHksWwbwrw5W4cWleJwesmiz5KXMplyh5NY0ynGfDpxmfDkzK5knYjslT4WceRmizyTxLiy4ysrnjTSnJaUY2cq8McTkvlHZlHPDjOjKV40jfkZylyVmXDOY8OWSfE5OHHSvJmaWKbKK1x8NjMcmejK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_102 : C (0x4000000005010000100000400000000000000,0x2000000000000000000000000002082000011150100000000000000) :=
  ck 17 "CbGxmmSXllGmxvIbHkeNG4dksbZDw5zyOMbk0Z4xqw8M+F4H8onDseSsziXkrkPIuxpxi5lYWzlXhypnKwy8Z5HNHhp3JpSxsqW4ssPixsONyw+RycbDf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_103 : C (0x5010000100000400400000000000,0x2000000000000000004000000002082000011150100000000000000) :=
  ck 16 "I6zMcojXjG4snDjeDsxsqk3Gjh2Uz4xqPFh48ax8NoXYs8Zjphdi0eMZfKjOUZxni3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_104 : C (0x5010000100000400000000000000,0x2000000000000000004000000002082000011150100400000000000) :=
  ck 18 "NKPI5jyOpNGnHhxslvJSluMryUrJqxuTMtY0nMZZ5UnNJcZT8qNZi2GnI+Q8meKcOY+M0HcosuWNyaZU/KNjM5OjOVQ+MtFxk8OOeHDjjymTxxh5xlGfJYZx2Tk3Gk4zZNlN4aXNKbxiuVRp4ZysblGxnGjZknSnkytxOY08ZOSsPJZuSnKz4HZjMfGOZxmodyLjeSo4svIdmNG0c5w+LM0ONyrE5HjLGdkbnDOOMmZw9yuMPKclGK+XyY4eUrhsp2NNJZsWo8eNIeU8w5M8ZjjZXhjxYvMozxng2cjsjHh5HPIzNSLybhlssa4df"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_105 : C (0x405000000100000400000000000000,0x2000000000000000000000000002092000011150100000000000000) :=
  ck 20 "MZspyYZeUeTyHDkx+WUzFp4kfJpsuTRZXOHEbsh7JeMU408OS1w8mR2eUPMWacljhynyo2ZRncaGzibLlMx+Q7TyqRnh05Jx40cTaxlmZ4HnIs7EnY3xpDzjSyk6XGsmi7FMleTMOe40c8pWVpMPiymZ0blSzGsNuTGHcrlRjxZyOclmPwzjlDjzkXR4syaZSjxbxbJVZM4zMfhyZlYzPDWRx45NeTGly5SjxcmjYPxpUZwW+HKnlymmUuOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_106 : C (0x85004000100000400000000000000,0x2000000000000000000000000402092000011150100000000000000) :=
  ck 14 "LHGOcOVw0eVlHFy4zjKpXI3xlmTPFpHGY+TMOuVMnxmouWU1kxyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_107 : C (0x85000000100000400000000000000,0x2000000000000000000000000402096000011150100000000000000) :=
  ck 18 "UqcmbI8jHMx4csY8pTjsryZSlPOHFbJl404K9LKO40xyxkzhsfKLmNjJuU8YrWMrk+NJyaNhzLlxmkzyWTMuJvKNlQ8ZvFouMm5HV8NjDyrjGxxZkw3eUbHRZjeSOOGuKw3GPxpTw2ZRsc5NPlSJfQzlG5yZmGyseTWLcOaY0vi1HGVNnGlnlQ7RjVZlGzyo5OVwtqHxhx+NMw6ck3Gk/C044wuVOTjcjXC55TGWjLco1jPKOxThbHmONPicrHjHMmwtbKOWPJmZH4mbHJjK8qY5S45XjVTJpyTZxso1mTPDiZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_108 : C (0x400005000000500000400000000000000,0x2000000000000000000000000482092000011150100000000000000) :=
  ck 14 "LRcxlPKjxOHZU8ZZjQ+RrjMbxaOlM2SzRyV5LGx8ZNmVY0yeMbHGXjlTGZ8qMZmPjjKnmTUPP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_109 : C (0x400005000000100000400000000000000,0x2000000000000000000000000482092000411150100000000000000) :=
  ck 21 "bDh1yU2PE0uZcY4nyVZMyrknKXMWW5TMnYnJ8qUpbJsbisZsa5TSyZXxmJml4V5VB9HjSyvKqRyrOHKbLkaysrKbGZQ+LlPIueScWySzlYd8mORZcZy5LSLeSsbGuEZ5XFTlyHTmNcqXJpQ2eGcxbPknDZw6ypjZS2J2UsWjXKY43ODbcajNZkzZOViwZ8bjJZxc+Q4nk1KvCZzxljHZixw43ksabFTluTPKY05Rs5OUxw2fjJsozlyHpzJlZOPGTlnGeMaY0rwzLhbLnC4h9G4cccz4spxyOV8i2R5M0uRuVYsHcoZ7kyNzKNnKmY2TcaM7kVljf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_110 : C (0x10005000000100000400000000000000,0x2000000000000000000000400482092000011150100000000000000) :=
  ck 17 "LJxZJzjM5WU8aHmMU+MctlWTLyQ5Ph0mZeJxssH4cclo1xobPiyyHbGpHyoq/GOI8aL4zKYzjNxya5JzHGscVFyPlyaVY+TSN0m4cyHbGSzlXKOYeNxpT8FcyZY1xjxmT5IfGRc8YnYcsmeYpxq3FSynk0vKUYvmR4zh1kys+RrJqXKmZZNxozODsjnhxb5LJLw6PHI42M/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_111 : C (0x80005000000100000400000000000000,0x2000000000000000000000410482092000011150100000000000000) :=
  ck 22 "EtGxRtxpcZmLGyxqV5KcYdnKxplONw0eVHmeNHGymWWRpnLjZcqnGZUuUW4zeNKrKXTI5G2eM0rGyk42Nw7KZbDqRy404y3jSrSOyVNEtvDlOWMacO41xjjZjY3xmZNNJsuKnWFaXKpi8VYsznlRspcjkbyZY1kOcXjysaTU8lYbleSbBbpTRuNcNZVktKnypZLZsZMT4W0X8OUXK4zMppsym5Qzi4zylM3KZjfKY0zOZZSmeUbkch6nGF8f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_112 : C (0x2005000000100000400000000000000,0x2000000000000000000000490482092000011150100000000000000) :=
  ck 19 "TLB5LyqTZOTmVS4seNUx4OymZyZHxoc/Ic5GzGN5G5KfKpLh0Thc8ZS3icuUY5cnIy8ZmJ0nxmTkzlTPjVVGOOY3Mljy8amG1jTKVh2eSyNPLZYzDnHkxzGZKeU8nyTOZMa4PLLhtGzlI8zJYuTxWnkzLMkbi5WSNxs8ZmzDovizMjouNwzmcmlZOnkqyjivSavI2qUzOUxVuTZM2MrMm0nkPQdo1WdjNKjNmcayaZylpWaMtw2NsZZTlN4bM4ycw2VcOhdhuyNOks/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_113 : C (0x5000000100000400000000000000,0x2000000000000000000000492482092000011150100000000000000) :=
  ck 20 "BVNGcplmVzJZo8aVK7KJuPDS7DYPcpkWzk4rxOVorNjOTRsq41MTZfFU2VOVkrGsmZ5VMayuLKcOc4yrDhvlNGNxsabC6U/GGdZKnLOF0ZmNzJeNKnOTK8Ysaxpw7DpTjXGjiyeTyjjeReNSYp8rEXtknI9Gv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_114 : C (0x5000010000801400000000000000,0x2000000000000000000000000002082000111150100000000000000) :=
  ck 18 "BMZzGZcmOR5TFyeMasfI0WbGxrlJsWxm5KcWzhZlPOTUpyqLWWfIzlYy5TGHyV5JyyWZVyTnnFqTOMw5cV8pVi5lM0pbKxyozK2XkbMjluRxWqMbleTMbE2hz0WsZjY+Go5PGZcpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_115 : C (0x5000010000001400000000000000,0x2000000000000000000000000002082000111950100000000000000) :=
  ck 19 "GyY8ZnGVZk0eZCew64XZSWycpcY1PGZM8OVpxONl5SxrwW2kssmcqXKyTbFmkcsfkxzKk6XGaLZT4jxyPJLlj8jmG5MpjnJTeLI57GZOTlJmTycy4ccmU45ypblMtKOPDxlY5NPhxj0cpbKWWDak9yTONk+UNsOaJXG8aOVxSx4xzsTmWTGXjOcjhuUmbjM0nlRq4t8lRZyeSbR5KdOKy5UaZcqaymRx5PDjPkliecOx4nJZsLc5UdJLmcJczlw2VWHeKrLDcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_116 : C (0x5000010004000410000000000000,0x2000000000000000000000000002082000111151100000000000000) :=
  ck 16 "0jmGzLhVy8mYOfFM4uPDMbkxuE8p5NQ3yk0p5Mw+US7jMvKSnkWymcYno5eGyK4/GpkuSyeHOHHMOY1xo/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_117 : C (0x5000010000800410000000000000,0x2000000000000000000000000002082000115151100000000000000) :=
  ck 20 "R0pzRjhuLTxmY2VlZRs5GzMmXxlpWMzjRyVjnK5MWyw2cjOfEbDOSvlTKnGNGfG4i9HGlkvyZhxy2SvKqaKcsnjThWrLKjxXjJlcTziyXGkbG7GNiuNmcqY2TPlRjjxrGXJZiyvlLGbLKyOTng2sbE6PGWS5fGJOVxlnhzLLJsljeLHKZOM3GpXHicbFlc400ZjyZxlcouaclmyZlY8Wpk2Njf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_118 : C (0x5000010008000410000000000000,0x2000000000000000000000000002082000115951100000000000000) :=
  ck 16 "ByXGOjcWNLKmcsm5TOPCx5JpcmdD4tykso+S2MPXJk4XlJPJuC85TMlxpssW4tKeTSyuMsYesOS/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_119 : C (0x5000010000000410000000000000,0x200000000000000000000000000208200011d951100000000000000) :=
  ck 18 "U0rLLDpTk4szG8aY1jWNZTGsuMzxhuyS4dxqNZlTJp40ycqbI2OnKmnlFjWaxorXKuMscWXG8mZDzIs8Lj2MTxjpyWYzW5MxnGZScl5XJmN5Mmk2Gc5jNyY2Mzyllk0plWk/GlLGcn4qxyaXJlYp4zGrY3GmZZS4nKzkmPYtPI5R5I4+Rn8WVOSw6W5Sssxa0ysqaZykcdjM0uLG3KNmU3FmfKinWHMqcp5hXKHjO5QyccZ4zlNGlzwfJOVYqPY0fIzuUZY4xlzktKPcqqcUnGZ6f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_120 : C (0x5000010000400400010000000000,0x2000000000000000000000000002082000111151110000000000000) :=
  ck 19 "pLScpclsOk2cmjNleUxzymOZkdjcmTlnEcxsbjGhvFZ43KHLOSbkxzC5yOXjJy0nJxOoycZ44+RczKWY2cZfBymNWTM+D4dwo3FnKsN5DbK2MpmZTNFqcmuHONG+JPRi/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_121 : C (0x5000010000800400010000000000,0x2000000000000000000000000002082000111551110000000000000) :=
  ck 18 "BqTxlcsZycqU4uLNPGhpco8j8mTVjHkyw7lGyxsi5xabkcTh2Vx8ZZSWnLirLLGjeUXYbhxsxlnGTOTcOYuLLxZMWeUsseVPyUcdhXLC3hzFw1mOK8OSpy5G43cqjLY05S4dUOcw3FpjeScOMuRtlLyVot4yyqrGPDOZcVTllNyUeVLK2Urhk53FrjJnKZcrxTmTOFlzJlj4zg2ccaNypNO4xzGPJOcS5sZWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_122 : C (0x5000010040000400010000000000,0x2000000000000000000000000002082000111d51110000000000000) :=
  ck 17 "VDkPZV0nJNlljcZlLyMfI4zlUPZTTJllLK5yRy7KL8lLmUdZNI8qOS3kWwto8llleHG0NsmWUs8jHjHjylZlPicyVzKZyYs6XHyZTpRtFZOxZo1KX5JzLF2TSXjE2o/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_123 : C (0x5000010020000400010000000000,0x2000000000000000000000000002082000151d51110000000000000) :=
  ck 20 "yxwuU5yNjOTOJs8o6TjMmzjORqXDxpZPRhsvGVZ5UY42PTEbm4tSnFmybFmjkvDpLLk5TRpfJjU5R41jPFlkqxeVJjX5TGyYU7xllcmONsllkrOcmjlK5T8lWLM5Mjxx5MccpWWcWZyZMuVlS8vEzGeYzGLk8ZjpPlGymymZh5w4rLuGNjlcTpxlkz5NRsylacWrI7C28pK4w8sjbjJPMyZ5MY3P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_124 : C (0x5000010000000400010000000000,0x2000000000000000000000000002082000171d51110000000000000) :=
  ck 20 "x0cLbDSsuTidjYzxZi4xYzYzySXPI4yyzleVUmrGnDso6YypbVk4tjMcsZ8akuZNTw1pGtmfKizixuLM4POHSo2LnC6sK0eRsam+HTNGjbIZ5OPENjsWc5RnY0o3xlNHZI3ZDvJjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_125 : C (0x5000010004000400000100000000,0x2000000000000000000000000002082000111151110010000000000) :=
  ck 21 "THHRZjVZjHDnyVOWmVSnGM5xnLkrJw/E5WZMmdhxi2VL5KZY43XKSsyxcjeUxnJTlk+UPFeNLDZ3KUbjFuRdkW5TInS5yS4dZyZ4OxbGyVjG8psaZZV4bI3Jjcj4p0q8ZocWXGxjmPjMifDjo1Y9hyiePGZ5UZyYsxabyN5Rbksllh5HHnGTk4xyfGJ4zleUnQ45bGM2Vxk3lNJxU2TLjM3JjYz8SOcWzLjDx4xj8lmTmNjUlypWPHiczDZeGtIznFjZxlWYdT5DHcTrxktGWZ4s0pWyeU2SZTxiro8eRUcuNypHk3Lki7MyZnKmcmjTeGyOHnIXg2/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_126 : C (0x5000010008000400000100000000,0x2000000000000000000000000002082000115151110010000000000) :=
  ck 18 "cmHyqcw5kp2SsmYz8ONZYcqyxmeDxwznkmGcuS5yWU7SfJmjNlTlUx4ycycmU8mUVm5YzNhsvjTG8mLMzk4ybJ4bDsrlSuUZw6lyOPxljlOLicbSZyuQ3LLiy4VsbKf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_127 : C (0x5000010040000400000100000000,0x200000000000000000000000000208200011d151110010000000000) :=
  ck 17 "xmVyjk4nyY2WTjK8sTmR42NyjRjjjeFxPTirLI2404VnPKNiyyZuMmWOnKOuC9KjK5OU+LDzHGcOPgnyXKNjLj8WTNYtSly4zFnG4jjk8sLYzceRLc8VHpNORzOVTGyZnKbFNXYyrORF8m2GlYXMXmSnw5hbcmi3GuFbFx3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_128 : C (0x5000010020000400000100000000,0x200000000000000000000000000208200015d151110010000000000) :=
  ck 18 "FKyxTg8ryZG4p3IzNknKeWKjOco42U4XJ8WU5WLKzhzJZnGaeNMmvkqcyysVZSzlyk5pZPkpY8aXGWOM5M8ZWG2NGccrjMyfxLKY8OeVScbFjuMsnGcVzjS0pZyYTx8Z3KY2M0uNOTC+MaxqOPC8mizM+SWXI2ZyPkbMeHUOPK5Sw5ZRqxbjxakzFrJvKSdlZcqlZ8qkynOI3GnMk3JluR2TOTLJlY8Y2TcW4xlnMcos8j5TRpnFOVONyqYrZyo1ljk+MxlOTXGpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_129 : C (0x5000010000000400000100000000,0x200000000000000000000000000208200017d151110010000000000) :=
  ck 17 "BGcpVaPIti8jiukymc4qTzk8ouizLjMZbyZZjR0o8Ww+ThpxhvKeDlk8rOMVxmnB43GMeyaVyjpPyljknFuKZs4ZxpZ5VSVjY8qcbKVnE4nkspvjFHlymZNMri5UzHlZSpTPGPyY1jLM5PDOaTciy2Y42TI3f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_130 : C (0x5000010000400400001000000000,0x2000000000000000000000000002082000111151110010100000000) :=
  ck 18 "BGjyzMHU4tkzky4Wyp3DjYeHQ84cmXJysZZJ4xt4dMOPhHtJY2PjMrG5LMltxjKY9lWHY1hZx0nkcOxx5NKmjcZYzk8ZYzmM+Q4vE6csW8ORzLKsNpyOWNi3Gk5Zj5LTHjOS0mWMs5xWfKWRO5HZKp2SM8XKbGkuuUpcpsVqPYseFnMNWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_131 : C (0x5000010004000400001000000000,0x2000000000000000000000000002082000111551110010100000000) :=
  ck 15 "ssxpZNxbHGTKOPGT4zDyyl5NGlOeJjwuU8ONHlclHLkcWeQ8xZvDbkxLcVinjcqqYz8TOLK5MW4xtpJyXhjTHxnD8mTONRka+HLGXisbGy5MYexOcWbKZuUVPJjYnv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_132 : C (0x5000010000020400001000000000,0x2000000000000000000000000002082000115551110010100000000) :=
  ck 19 "axsbGOHlLk1yMT5THlyinmVhssxm5TGucVYy05yY5OWTLHKnLyS5MrlDxaxrlUycnlLM8pZjmS0PjLONMzGZL4xnTLFmeNLGxrLGZWU3IbZspllxWWPixtGVsxpTOU48aTLnlI8Z8ZkeMrG5LG2JxmcGelPlNKsZsvJGxxsmXGXlKcqcxWnDkuXGZXjJymeMLspmVjxS2LZ8aWMO5NLjM4lpnGaZxnDmZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_133 : C (0x5000010000008400001000000000,0x2000000000000000000000000002082000115571110010100000000) :=
  ck 19 "0bFpxZw8h2smlYsti2TlcYzKyauUympxXEuYt4ywyeWDWyrK8ZfFoyrY0m5RXC/FSx4ysS2ni3FmRnMw0zlOS8ZjG2VpNyWl40msOLnJcablFscxXLFcaZs4xwO5ZxbxheUx05MpnEvklxZsZXlHGzP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_134 : C (0x5000010000800400001000000000,0x2000000000000000000000000002082000115579110010100000000) :=
  ck 21 "cyjcounJONjcpmPI5HJlw4q2PKJ5XijdHG4smZNk5mNuUXIexk8ZPlMcNlNnyVkzi2OKmctMVsrjRleVUpzFZOVWXGvJjOOLLh1jMY7MjlNnGnKY5Sy5LKcm41PiY20WVyZnhbGsyak5K2SzZ8pkZ5KeMo+TKXlTRi1k3caSZyuGzDxmXjjGzDHizxpcmWNjPGlleMbIrjlyOM5kznkcrHGVxlylnicmXFJrpZPE4zlMs5TcTRuYtOVMxnjWMy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_135 : C (0x5000010000000400001000000000,0x2000000000000000000000000002082000115d79110010100000000) :=
  ck 21 "EcWmkyvKlPGS5VIfKaTYdPDiPjG0q4xyqMvJmc+SzKjci2M8oXLjcOLjRt5VKYOyecOeMaVypYvFnGo3kbTEbZI8WfDo5WVwO5HMtc8OhuNNRVpldJHlmJS5cvlMslmXGmTZTjK1JvJTqKeWMi1canlSmdMxymcji8aqLljlS+U0dJbKcmjY2G40+McmP4m1KmyrHI2ZNKTyvGVLh5MsrktPKOWVNMnKyuMvG5Ms0WGc8WjJzF/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_136 : C (0x5000010004000400100000000000,0x2000000000000000000000000002082000111151110011100000000) :=
  ck 16 "UOM7JnDG42Zxoa5SuXIyxeSnlcZQ8OnjDxL4cosrzJxZheMfGNUF9l4ZcWVyWWZWJ3yMcsyPjMZY4m8MuOxHPg1V4m0U3DnxmjHhnkPP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_137 : C (0x5000010040000400100000000000,0x2000000000000000000000000002082000115151110011100000000) :=
  ck 20 "FRVmXKcVjXDmNHDpxvJpKl0p4xypLknNnTiG3Vhsyw1nJ8Y4OxuNRI+HW8WjjNJm4ysqnZKdxahyXkbRi9B3kpk10mLLeGyjco8qNONkxuTSYzxWXPKicbG5fJRnlHKc4bOGZjLjw+NGPLGPjLRjsaXKymjMsnYyZ3yVjKL2YxapNlMaxfGlG40ucWcpjM+SOlxYyfQ4dj4dJnNKWXDWH5HJmcoW/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_138 : C (0x5000010008000400100000000000,0x2000000000000000000000000002082000155151110011100000000) :=
  ck 16 "0jxTypspWTOTlDuGsxply8kZ5U40qcyuKWzypjTKni0yxuTJyeMmWcvFo1lNljRuMyq2Gyso1PGZzjKzIvw2Mp2F5WUXYyyclyMrjyHxmcmXjSZxmZxjLnkOi8w5yM43w04ei2DtP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_139 : C (0x5000010000000400100000000000,0x200000000000000000000000000208200015d151110011100000000) :=
  ck 19 "xuxcNLiqXyLKeMypo7HkacpJ6VS3jRbHGleGzFsqLcqZNOXhzFpSTs4xc8qLkxryjYp3yU0xljXjSuMzKLclTleUcZsWyU5xOVZ4rUsmTxmajY0mvhbKxyPFyjo7DqZymLcpZjmXitDnJJucjbJWJ8aaaLfGVWOM2MsOPGmpY4bcjodjcoryWM5lOTTZTGyxuSZVlxuQf4nGh48jZxlbEzkZca8mmHnypK5MZ5VY5lVUpj4pjpK8OTh1KXk0yWTZ8oeLOVGO+SPIaedJSxninHjMfEtHipzi2M8Y5j5Bl43Kkxbkdi1Y1OUthvDjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_140 : C (0x5000010004000400000000000000,0x2000000000000000000000000002082000111151110111100000000) :=
  ck 17 "0xPGjcWR8mZkdjcplhzkszisZynxmYxsqy5LMTLjDvEtnGnKp4nJazlRxi8YuY3xJysp5LB/DmUnMuSzG5RtjMsZxlxK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_141 : C (0x5000010400000400000000000000,0x2000000000000000000000000002082000115151110111100000000) :=
  ck 14 "McpaTyjK5TOSxvKZZMbK8OR5NXDmWHI2HbisbMOVji8llM52SLlaTKbGnlFryjuMZmxoO2v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_142 : C (0x5000010000000400000000000000,0x2000000000000000000000000002082000515151110111100000000) :=
  ck 20 "cmw4zhxsZw5jxmcpLplWUuTeE4tk8W4yytZVGXKnGaR7hcmY2MfIsZ5NyZpnw6lTGVyLxjaVeMxOY1wuT4PDkzmxXKU2UW+JtDxyZZcjM5cWK2yaTeTUmrCy8rGk6nFlWlk3JY2cjaZR4rPGjlWTONjRrFjnicxsUydr8llkzGmThc8aOZ5TGyoTlsbLj5Rlyh3GuKcks48OnKpnJTnyqWVjOkpsaTll4xyxlxyOZeKxYVblRtyZkpWXh1M4y8mNJ4x8ak4y5S+UxMuLWxlOGzjK8YznGpv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_143 : C (0x5000100000400400000000000000,0x2000000000000000000000000002082010111150100000000000000) :=
  ck 20 "vSxmNxxGNeMpnymUeMrDp2SvGS4eQrzSXhvJOlY2KPHizLkpx2G0XKOfJZjDZ0lbJuMuMcW4cOyT5MktibJZlXHyo0eU5GXDcbslY1kqseFpOYtynw1jcobk3kVkx6NOUx2MPPGVkdGT48WPGVTg9J8K2k5MafixanGo1YdZMnKW8Rsnow88vGR5jTLi2MlppnGBvLkanxU4m+DbFbGHsHi3DqMnw2Yz5GTLvIs5R4aw25UPI3IznOJY+NUeTRZzI4bZjOPB6PksNwWV+MtKyqPB5J8XGKc4Xv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_144 : C (0x5000100000004400000000000000,0x2000000000000000000000000002082010111550100000000000000) :=
  ck 18 "FMZNJrkxl2NRzcplK05JT3KNlZcZM4R8bE54wXxxOOkfkmyVWVfGOiw7DV4sOXGbGuWTcHSeijh+VJi/Fo05Q+NLDlnJfGOZB9IryLWkdjNPhsw5NGn4W0anKjfKOK5FxXi2TUYc8WlY5GZSvkqnH4satFPKlnKyLkfGjKzY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_145 : C (0x5000100040000400000000000000,0x2000000000000000000000000002082010111554100000000000000) :=
  ck 17 "NnJaJpwedzBnNmGxleDeKycTh5yfBsdK5HG4POG2JxxjNLk5cpSzPJpWSx4p0njjeKjPQ7xDeTFlxNO5OLMlZS5jU8UeuSsykO3I2TxRtjMpxeNlRvJZHi3KM5UbYy1H5HGo8qMj8jqaS4zKxU7h0zylqMpspuMmzKPjVMqU5/GpisPlLDOOeNhcjh4T8ZmLLG8uHNGpTv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_146 : C (0x5100100400000400000000000000,0x2000000000000000000000000002082010151554100000000000000) :=
  ck 17 "MxyxZjG5cpMzFnMsK5O41JyM3Do1jMam8x4yLwuxkse4pxpyxZNXyji2YuMzHHoqVi+LMXFf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_147 : C (0x5000100400000400000000000000,0x2000000000000000000000000002182010151554100000000000000) :=
  ck 22 "BJsynDlSvJkp8mkXlMcmNjeSpWcYeVfKmVlGceUczicw4/Khx6UNj2I5i+UZ5GxyXHE2RsuHPJeNKbHMmh8NmVONyVxOUw+HMi3yjYzGybkNynDnFmYflHFmU+TMoPvkyqNOLUPVh5JvCbOTPEZOVxTl5cmi/FHkco+NNHhsbMyqOM3Go5RzjHKvBx5THjFx4sNLYz40NrGM+NL4sljJuPFKWeNw5PCbHkpuMmzyLOU/GKXGXCvIqx4nlHLLI+UO8pLht5JcY08ZkeHyNkXkysj+SnLJNjHGfEs40fyLFnJ5Jyq5NJyyyiy+HKXG41MqzNGodwukzsk5lcYbljLf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_148 : C (0x5000104002000400000000000000,0x2000000000000000000000000002082010551554100000000000000) :=
  ck 18 "VGzIdsM4xTyuUZzwVNOeLOKxyyNlPylKZw5jTw5mM+Q5XI5yY3kycJ2MfFZZSb8kpeGaiLyfKNJ0ekzyaOjT5G1LIPG5XyRzxmg8uUO5UsYzPG5KyNNjh8eTSU8g+Q/IfFmK5Y/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_149 : C (0x5000104000000400000000000000,0x2000000000000000000000000002082010553554100000000000000) :=
  ck 17 "TzGjlh8OXFNkzGOWXlMZw05cZ4nDnhsrLHMKfkPDWWSZvGUzlGbGjjZ4sW4rLJnFlzxo68g5xml5UsmZHT5NRiu5NLJnKGnOcskrZsaMdjXw4ccWnGcNxnlTDyyzJSuYx+MLcZcLoxnyHCey4ZeUZybJqV8Y5Rly41iM8ZlW3Ji5jWWVMsyvkM4bycWoc5ZcNlHlTyUzh6HSafKWcLmVxi2KzjYPf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_150 : C (0x5000100000000400000000000000,0x2000000000000000000000000002082014551554100000000000000) :=
  ck 12 "GyzGYrRmxuUmyjOHXhyU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_151 : C (0x1005000000400001400000000000000,0x2000000000000000000000000002082110111150100000000000000) :=
  ck 15 "Mw41w5ymaMdkPFOPPFjSx8OHyWK5KxuK0pl8OkPJ4xdHMxZcZMq4y/C41lMZbJmZ40lmHPGW3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_152 : C (0x100005000000400001400000000000000,0x2000000000000000000000001002082110111150100000000000000) :=
  ck 14 "DDxo08M8mK5J2MzxpljMZyiPwuZU8mB/jLyNlOYbFfFn"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_153 : C (0x1000000005000000400001400000000000000,0x2000000000000000000000101002082110111150100000000000000) :=
  ck 18 "EzSyxmbKcSuHkuM4yy2K3GOUtGpeU6Ri84qj4Zcq5VFlycpLfKak0zTjjMo2VcT4lWcOuSHyl0ozZ8RyrF4sxxswzmOcTO5G1MWGsvDbhcqyacJcfw7"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_154 : C (0x10000005000000400001400000000000000,0x2000000000000000001000101002082110111150100000000000000) :=
  ck 18 "BGSzlco4tjY4ynEzzkvJZTLjSnGpxa8jZmUrOMzlVGxpnGPkacpjTyrhspsWl4xyVjJ8XKY40ritkysxlc+C3GylpmS3GjV8qYazkxeNYycqU5yONZPJZTMblMZN8YdK7JWbKozeGw8cWTjR8ZhzzkOcMucZR3J3DmYtJnRqNkXw45eLRspsS3GTak0j+MqVjcmWfJkq0ZzjLjRsp5LLhyxaTmXB1pylNJ4yynlJnJpT4yfDjKm5Nk0eXJZk+UZycWNHjyhzjLSfGnhsxqlVyY3GTo0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_155 : C (0x5000000400001400000000000000,0x2000000000000000001010101002082110111150100000000000000) :=
  ck 21 "MZh3IzsZjYzsxkuZXIzUqaGXPKeDxbkayLxuFxxqzkdyRVjPk0nZXB1jJ0slsN4vGTyWOHR0xfDJp4qyWlxbiljOXJONeSozxlm8oc5kyaypxuRlyyZzhw5w/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_156 : C (0x5000000040001400000000000000,0x2000000000000000000000000002082110511150100000000000000) :=
  ck 17 "ER7SpQ+ZXGI1XDZVclmcvFkeFuKtxmmKpbZMeKxpxsY2lTkdhzyck42Mt4ax5S8aE+QP5OHVi0hx8G8M5Ulxl4rHD/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_157 : C (0x5000040000001400000000000000,0x2000000000000000000000000002082110551150100000000000000) :=
  ck 17 "MyVynI2Nh0nhscmOOPxxNJGcbuTLyR4Y9E7h40k8Y48jjMryZW48alkrYrKJ8ZcZ5Sg2XpxkwueVjB5y8ZY+LRnJjZVLK8mllK06MZ4sWWePE6WFxs3JlMXK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_158 : C (0x5000000004001400000000000000,0x2000000000000000000000000002082150551150100000000000000) :=
  ck 18 "BdKbHDLmR5ayVajY5NhcceTMcHZPkZxkvKZN4srGj8k1OUPZUpuRpcNi2NMq2NJyvDO5HKwehuNOHHHjLKuTMOK8rYbHLxqTOUl5N8HlgrsY3kbGcZmVjM8aZHjSeNDPJs8qOMn5RxjZxHkfLjJzJjQ9lI6XjQty/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_159 : C (0x5000000000401400000000000000,0x2000000000000000000000000002082150555150100000000000000) :=
  ck 18 "KsZBm+MOOeUi2fFWM5clNKGz4sycw+TOLFxVNHzJpkzOUaZyuKl0b2VDylYznhxHw8rkU5xjjxo2lNjHv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_160 : C (0x5000000000001400000000000000,0x2000000000000000000000000002082150555550100000000000000) :=
  ck 19 "EOcaGuXE5RjbKpPJHluTjMZmZybhzw42Nhycac8pjYtYmxyuNNGuKx4dRlcOi8fGak6VG5SyuRysplVyVm40ZG3kxTsph2TPKpJuVM4+UnGyi6S2UfE5OS1lYcymrJuUxm8mpSjlT7hy0dGZZWUrxjjTNh5HS8TiWznyNljScycypqeDjTxk3GpZR4dTylk0p4tG8qWHnDlZZ5MspaZYsPjMlnclHLOTlweNONJfEeNh+HGsk8jJ48Y5Mskzw+8lOLOTTOSsk+GxtJmXlJmPJZeSw5yUnyWyNhp3lRw8ofKVaM+MsbMaWPDONxmLyZFcl5KnJsm/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_161 : C (0x5000000404000401000000000000,0x2000000000000000000000000002082110111151100000000000000) :=
  ck 17 "CdGi9GhvGMj5Mbi8ZVKljyqYfiPMqxMbmeMxGfJw28Nk1NlRyZ4cs4yZypM3jFsbSslcRPw4e8lZZFxZyysmOeTJ5SnFnI28ZpjlGbDsqymLLPJZTk5PlGWcNlmTOMzYrKNyryaqLylMb8qYyyxhvicZjjcpG54dKZPOSzKyOVOcWLOxqWUtwlnjVhsuRz4yTnDTmXHFcUO2Jlnf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_162 : C (0x5000000400800401000000000000,0x2000000000000000000000000002082110115151100000000000000) :=
  ck 19 "SYx8HmxLwzaNnFh5Y0eJzHKlnjMsWbjGXRnjJ4zJOPIePLkzFjymVyqXGpTxHl40bMjM8WZWVfGG5NKrkTyjp4dJpvDmZWHJxZPjRTl4xlY18mhLc5HkqZsaTHXGkbcLHkzGeGvhsazGY5ymVSrYZs4xb4XDwr8WUyVs5LJzksspnOI2PFpZkvLkxbE4XJeceU0ZypyY+NSyck2Hyv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_163 : C (0x5000000420000401000000000000,0x2000000000000000000000000002082110115951100000000000000) :=
  ck 16 "RsOzI5lZUc41cidYcnw4l48WORsxPixceclTHjUaXkyceVHJsjNnKo3xlkanwbOaNWHSPE7hsao+UmOwubks0Z5TGcTjOcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_164 : C (0x5000000400080401000000000000,0x2000000000000000000000000002082110135951100000000000000) :=
  ck 16 "DDlOTHxmLnJMeVGzkl8qVaOYpTzF5UOljxzFOM5UPOMa6JvGSyZs5Yqr4rMPJMecozk8LOY3xoPJx40nknHHKeTJjPKxlpWWOStLxWZSa3DZmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_165 : C (0x5000000400000401000000000000,0x20000000000000000000000000020821101359d1100000000000000) :=
  ck 21 "CclbBrRl1omyjcm8pUsWxnOHOS8lZi4co2meNE8Yzxl5KyVWRs5wcesqNGXkVs5FtSnJxZcspj+HTLDsaOsmyh2xjNK5SsuU0uVMph8qZyeUsp2RyD/lHKh1nGHOUuNyNxljWGm8ZNWNLmNRtPCtkc40vJhs8aZkbG5GjtOTDz5NMsyNjRvDpcTh4jS5yXZRbTxpo1k3I1kydPGqTox5LfFMzmZFVseNWMY8LuVUpyqmVWVUbLwnjeUo2cyZw2mLHK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_166 : C (0x5000000000400401000000000000,0x2000000000000000000000000002082110511151100000000000000) :=
  ck 18 "JbFYbxo4bwm5TitFNweaVOPB7lJsYvJnk0LcaYXfKWLOU4uLJRso/hOUbyi4c+Rx0anKVk0Y3FvK8WSc42Mo8mPlUcHleJjx4stGmSw8ucNrhcrGyaWK1jyWVZZMXjJl0xlvGNlPhzGcllYvxU2TZHYsNw2cuMY45eMY3GRwtvhyStmYyfKYeTnJZlT5TGw2lPKTsaYuUthnFsfC5LismVcpvGV4lmxlcjOwzlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_167 : C (0x5000000004000401000000000000,0x2000000000000000000000000002082110511551100000000000000) :=
  ck 18 "BHKjccZlcWhyxryS6OU4cdi04zyMxeVI7OONGnGrjTKmcTuNKOPEj2ZXJlQ7lk3jTI5xY5iZjzPJjORvItk+NMObFnGk7GOGxuM4szxpWUsVnyU4x4dOHLLGnZUbQ/w5TRnGY8Wng0fh4yM8lS4cyvGGzbJjHGnxh8ky4Z4vlRsrDxmVh4srxmVPjNDYvDjmU8ayco2ZVjKPMalPPGZYzxZYeSc2VRvKMTeMsuTjJ4cdL4cqjnJlxpjlTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_168 : C (0x5000404000000401000000000000,0x2000000000000000000000000002082110515551100000000000000) :=
  ck 14 "BFxjY0eUo8ym40sbix8ozlLkzLk0m5RsmcjuKyccTmxWMyxuMzKc5fGaSeNZkk8yZZeLUayjcxPGjM4xkveTFWxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_169 : C (0x5000004000000401000000000000,0x2000000000000000000000000002082510515551100000000000000) :=
  ck 18 "BHJyylmHcWOPGaTVG5TTSceMyZ4cp8qlY4zkqTzGco48os45L4PDlxMeNmR3JWaPijszHKlOcY/KOMuWJ05VKyq0Y5Xko7issk6J25NTMWcOycWqTTmPDOI2x4Y8sl48alTLmWPk0ppJ4o3Lk8aNYbkvC6HLjM3hcpZOM9Mk2ZWWXKUmeZw5mLjl8LZHjLM5LKWw6Nh3E8uTMxqjSrReHxjjY3GZN5RsjyTmi5xpOXGWHM+UnI41OS3KkuJxjht5TLORy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_170 : C (0x5000000000000401000000000000,0x2000000000000000000000000002082114515551100000000000000) :=
  ck 11 "BQecZyHicifHhccY43yaocZnFjl5MpnGR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_171 : C (0x5001000000000410000000000000,0x2000000000000000000000000002082110111151101000000000000) :=
  ck 15 "BLJlOTozOMeVUTPKlk8lk2LeRzK0psjTMm8oeR+TMkfKrJp8ajlNG2NMylnI1jyOTk4+SxsOHnDZozclG6PJkucEvSblHlLfKUx5YyqVPGcZZeTLGOTNjPGFdi8o0vjRysbRNxReON5Jh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_172 : C (0x5001000000000400010000000000,0x2000000000000000000000000002082110111151111000000000000) :=
  ck 18 "NIs8NZQ8bJmRjyn4srHLKHOMm8k+TJw6yPHKUx5MnMvJlnykbjOTjTg22MPGseRnLGw3lFpY0eWNPxlqVUuHSpGY3jFbMeXKNUbFeI8vhxsrDF2jcpirPjMbMsU2cPk0pWjU8Hf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_173 : C (0x5001000000000400001000000000,0x2000000000000000000000000002082110111151111010000000000) :=
  ck 17 "xnDRrJeKspyNl4zDjOM8plPkmnEnjRZPcpmU4XTGcjfCdHk4zfKU4ziyuLHjDscljxxmTcZLLHxobJrkxb5GxsVjYzk5SmUbymeKcvGRuNL8mNSnYtkq5GycZM3JhW3E2ZZUnPGkxtO2MyzyU2MuVG4WPDL5SxjjkrjYW8jmOGyeK1yll4w7EvEO+VB7JTmNwzkw+Pi0nGmk4mxsplT/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_174 : C (0x5001000000000400000000000000,0x2000000000000000000000000002082110111151111011000000000) :=
  ck 20 "BDxw5HjDPksUmc+UOG8o4+R2SssxOeVJyplGk3LizFk2JxvKY1x8WWPKlYctyWYw+OT4cUnyZxqHPJlZLJcvDaTjkXPknD8NqZmlHlJxcco8U4sZcO41clJ43kyyUeNxnyTOUWxaZnjKPGbizGjMmV8TTpLYY9w3GkbuMcU4suMbJnxaKuNL5TK0HcOcplf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_175 : C (0x5010000000000400010000000000,0x2000000000000000000000000002083110111151101000000000000) :=
  ck 16 "TMrKWSucZwuMvGOjTkl4zyo2VJ5UbDR/EabYx4xjfB45UVjuHZKzE2Nxo+TKqUfGcZmNlwbo2FnOMbyYZy5TYsmcnLyZOU1jS2UrKXLfEcybYZyyM8s5NZI3NGcaLlPGpjHYc8hzh4WT3jKtKZVOUpnOxjSeGtKjzivJoPOMmxzjT5RnJobPMY6G2Hyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_176 : C (0x5010000000000400000100000000,0x2000000000000000000000000002083110111151101010000000000) :=
  ck 18 "XMmoyZ4eVMrJp7EXkpeTKyRvDL5SZxsZlWKZ3xaU0rZSWPOUzKeUm3GWWJzOMmcY3jMsqyNj8WkpropycLZG43YU8cVi5L5SFuwdWMzLSjabJY+KsdylNktMfhXGwuVJ8pOY0zxjWV5Fcka2MvDsU40y4yxeU8pZjjZK4zlKnHGWcjcpJ3xOhbSmTmeSszGrY0rLjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_177 : C (0x5010000000000400000000000000,0x2000000000000000000000000002083110111151101010100000000) :=
  ck 18 "SNsaksNl5xqMrJuTLGlPyUuNg82NMsvJizG5S4s5SPJbJW8ZRlyWo+Js5Dw8mUuclqQ6Wc4zPJPicZyNOxnIHxY+HfE5k4uLE9knGtxkWni2Qu4k4zbGcnE54alcjmNZUxrKpnPC6OaUnGcvhXIeVlsbJpozjk00xqcuR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_178 : C (0x5100000400000410000000000000,0x2000000000000000000000000002093110111151101000000000000) :=
  ck 18 "BUNyVnGY5VyxlcozXI6o5WOQucmXjRljXjIcbxyaUvhxnGjjcnyaNjDuNkk8lw3lEz5NKnJkz8GeWMpZPiyktZOTyR8S54sczFcPkcjcqi5jRvGnI7yTYuRyspxTpjVxqYb5UY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_179 : C (0x1005000000400000410000000000000,0x2000000000000000000000000002193110111151101000000000000) :=
  ck 14 "GtMKzjS4nGfGU0Z4Vs8U44nG8ZjHLh0uJxWO4nFnxqR1HDjeRY7Gk8qjG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_180 : C (0x5000000400000410000000000000,0x2000000000000000000000001002193110111151101000000000000) :=
  ck 19 "SsyNhuPDpYfSbJOK4sxrxmGPxpWHYbDeUbOGdRpY9DpGxsz4yxpHyaVxqXDlh2Yy+UVrE5GuPEcdsqOyOOF2PDHjNymFsc5S0tlFfw5TlJ4zkXGeUycczhOspw+TFY3ORyaWjY8OiXWUspbFs4byOcOWYWyvlFxlNxhyPkbPKOLHOPKUrjsHvBi84xw5LxsH4snhzSrhjDpjPkbxNDnOTjY3GYjdeRozjKzhw/KWjHbFWM4+GQfPI6SxecpjZxM2MuTGFvJ8OofyS2NNkmyXZMbJsHyalk0yyeLLlyo4yePlGhuZizPG40xmjcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_181 : C (0x5000004000000410000000000000,0x2000000000000000000000000002093110511151101000000000000) :=
  ck 19 "nLGscqR1cjJzxxOWLPKilPQdh54xnFaH40nOVUbinJlTmcpo1ciuTXJZg8bZ8qlNOMrLJcH5TUsdknJtMplTGV8o1PyVlMx5Lk2MZ0ouVcbhxl4dSmSzktxmNlZkw3PEPOSW2RmzI74xmTxaOcpZibNY8Onkxssk5co/I1mNYzLjMwtuOS2KS7GOSrcZXDnjGnDw8HZXIy8o3kcYPHOMnPGjw3FjOV5GyodnPJY6ZSuMbJnKeDjypHzk2SWi841KbJmT5UsxsZHpNwfB7EuOLGl+GWMeTZR8jZMyuVMbGvIzOeKzLRk2J4bKbcZOHLkHrG2UaXLGm4zHxSeVLHlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_182 : C (0x5000000040000410000000000000,0x2000000000000000000000000002093114511151101000000000000) :=
  ck 18 "BTG8OcZWZWGcbxVrGYZ2GVNw47kbI5xZZyylmMdG3HirJHkbK/DjY0qXQ3hyqeHZSXMLlyWaWRsK6eF3IXZOUNxcqeDxj8pi6TKxlybY1Ma14sk3DJqewZz4LaTxM6NGeNJmXyoeHjJfDaOQr/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_183 : C (0x5000000000000410000000000000,0x2000000000000000000000000002093114551151101000000000000) :=
  ck 16 "HC5UzJ5K8qTK8iceU8jhY8rlY0cPI3K8oxlXDwwf4bLg5xLnIePlMsrQj48ZVkbiZs8jOMbypTF/GmOYxldJbFbFpZOPjLDZyhvItnicyci5UcnZMjjnkxpZXyTkbZOMceQumcjn5UsybGjyWVlJMvIfJZeMWzyh0Z2M5Rji9krg2S/jHHDHljbSZjWHFeTGxeTQ7yqJ2VSc5MmU+My/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_184 : C (0x5000000000000400000000000000,0x2000000000000000000000000002093110111151111000000000000) :=
  ck 20 "Caw4azzFpOOMccHmlPiyymcZxl4ZsbFWPE5lOxk5SuNRvItZ5G0LmcZRlzG8WOS0NuU43w4mx41R2DbKTkrLlK3Ko5h+McyZWLNLw42F8ak7DOTQ7Jl4jbUalapN40G3Gnykc5MdGOLLxlyHuGcq+KyMrMuLK8aUtixPMNLrljSrGZU9ymOR0njGRvZGW+Rox5ix08ZZKxayrPI0o2x4qynkljPKuSw7FnfKMZXG44cZc4jnI4vhjw0xuMZo3cLeTFySuPJOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed0 : ClosedState 218 (red0, blue0) :=
(br 64 (br 78 (br 90 s0_0 (br 91 s0_1 s0_2)) (br 100 (br 88 s0_3 s0_4) (br 88 (br 124 s0_5 (br 94 s0_6 (br 115 s0_7 (br 127 s0_8 (br 130 s0_9 (br 121 s0_10 s0_11)))))) (br 94 (br 77 s0_12 (br 81 s0_13 s0_14)) (br 91 (br 115 s0_15 (br 127 (br 79 s0_16 s0_17) (br 136 s0_18 (br 121 s0_19 (br 130 s0_20 (br 82 s0_21 s0_22)))))) (br 82 (br 92 s0_23 (br 90 s0_24 (br 93 s0_25 s0_26))) (br 76 s0_27 (br 85 (br 90 s0_28 (br 80 s0_29 (br 92 s0_30 s0_31))) (br 79 s0_32 s0_33))))))))) (br 66 (br 72 (br 92 s0_34 (br 120 s0_35 (br 134 s0_36 s0_37))) (br 80 (br 100 s0_38 (br 82 s0_39 (br 76 s0_40 s0_41))) (br 96 s0_42 (br 48 (br 76 s0_43 (br 82 s0_44 s0_45)) (br 104 s0_46 (br 40 s0_47 (br 120 s0_48 (br 32 (br 128 s0_49 (br 144 s0_50 s0_51)) s0_52)))))))) (br 68 (br 92 (br 82 s0_53 s0_54) (br 94 (br 72 s0_55 (br 104 s0_56 (br 96 s0_57 (br 128 s0_58 (br 136 s0_59 s0_60))))) (br 100 (br 96 s0_61 s0_62) (br 82 (br 90 s0_63 (br 93 s0_64 s0_65)) (br 91 s0_66 (br 85 (br 90 s0_67 (br 98 s0_68 s0_69)) s0_70)))))) (br 72 (br 92 (br 94 s0_71 s0_72) (br 94 (br 120 s0_73 (br 134 s0_74 (br 176 s0_75 s0_76))) (br 88 (br 74 s0_77 (br 62 s0_78 (br 89 s0_79 s0_80))) (br 85 (br 74 s0_81 (br 77 s0_82 (br 80 s0_83 s0_84))) (br 82 s0_85 (br 100 (br 89 s0_86 s0_87) s0_88)))))) (br 76 (br 98 s0_89 (br 100 (br 48 s0_90 s0_91) (br 102 (br 88 s0_92 (br 48 s0_93 s0_94)) (br 96 (br 62 s0_95 (br 52 s0_96 s0_97)) (br 95 s0_98 (br 104 s0_99 (br 99 s0_100 s0_101))))))) (br 80 (br 100 (br 146 s0_102 (br 46 s0_103 s0_104)) (br 118 s0_105 (br 115 (br 98 s0_106 s0_107) (br 130 (br 82 s0_108 s0_109) (br 124 s0_110 (br 127 s0_111 (br 121 s0_112 s0_113))))))) (br 88 (br 60 (br 71 s0_114 s0_115) (br 52 (br 74 s0_116 (br 71 s0_117 (br 75 s0_118 s0_119))) (br 40 (br 70 s0_120 (br 71 s0_121 (br 78 s0_122 (br 77 s0_123 s0_124)))) (br 32 (br 74 s0_125 (br 75 s0_126 (br 78 s0_127 (br 77 s0_128 s0_129)))) (br 36 (br 70 s0_130 (br 74 s0_131 (br 65 s0_132 (br 63 s0_133 (br 71 s0_134 s0_135))))) (br 44 (br 74 s0_136 (br 78 s0_137 (br 75 s0_138 s0_139))) (br 74 s0_140 (br 82 s0_141 s0_142)))))))) (br 92 (br 70 s0_143 (br 62 s0_144 (br 78 s0_145 (br 82 (br 104 s0_146 s0_147) (br 86 (br 73 s0_148 s0_149) s0_150))))) (br 60 (br 82 (br 120 s0_151 (br 128 s0_152 (br 144 s0_153 (br 136 s0_154 s0_155)))) (br 78 s0_156 (br 90 s0_157 (br 74 s0_158 (br 70 s0_159 s0_160))))) (br 48 (br 82 (br 74 s0_161 (br 71 s0_162 (br 77 s0_163 (br 67 s0_164 s0_165)))) (br 70 s0_166 (br 74 s0_167 (br 86 (br 94 s0_168 s0_169) s0_170)))) (br 96 (br 52 s0_171 (br 40 s0_172 (br 36 s0_173 s0_174))) (br 100 (br 40 s0_175 (br 32 s0_176 s0_177)) (br 52 (br 82 (br 104 s0_178 (br 120 s0_179 s0_180)) (br 86 s0_181 (br 78 s0_182 s0_183))) s0_184)))))))))))))

private theorem goal0 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed0 c hn
  · intro x hx hb
    have he := redFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption

def red1 : Nat := 0x5000000000004000000000000000

private theorem redFacts1 : ∀ x : Fin 218, Bit red1 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 62 := by
  dsimp only [Bit]
  decide +kernel

def blue1 : Nat := 0x2000000000000000000000000002082000000001500000000000000

private theorem blueFacts1 : ∀ x : Fin 218, Bit blue1 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_0 : C (0x1005000000000404000000000000000,0x2000000000000000000000000002082000000001500000000000000) :=
  ck 21 "EmzJWHSaceNMWxTFbNmTcmMbmZeXGMy5DXxJzMlnJsaelFbYmcWbGjY+OVykcY3C7YcqlZdPFmToaxnIuNjSbicryeRh8ag+xkrlY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_1 : C (0x4005000000000404000000000000000,0x2000000000000000000000001002082000000001500000000000000) :=
  ck 18 "M7LB2VhZmeHUsTZcOXxjks5h0nKuMWHxabZHcajRl3DjmEexyrg8XKuU4WPMktOPJlLuGw5yVlUreGJyfKTxRbG5krw0o8PkdnFZ4szJQ0+NRbPwblKj6TGm4OywdYbYbT4dS0Y4rF1xqk8FzjjcqZWNJ25FYON04ncjWXGS055FUrlcMdlbP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_2 : C (0x40000005000010000404000000000000000,0x2000000000000000000000005002082000000001500000000000000) :=
  ck 21 "UyylmMO4xrw45jHk5GcxvGg7aTweNnI5TZMWM8bjZJjM8fJWUuMo5ZcmY1ZeRcY8j1jSmmTXDFng7LzkyYjjzo+LSmVsaUtxpcZmmZicn4zRORs7KbGajSObJ/I42Y2NOS2TZHQ8aaY5VlGy4c8WSfkw2yOVZXGOcXhNnFpVw8WnyYatk2RYuGw+yZa5GPDl4xyryqMsbljLjJbG8kbmjGw+HRp5RjxTnks1Mqy8YtjNic4jXGmuLKnSrF4so5YzYadxyj4TynP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_3 : C (0x40000405000000000404000000000000000,0x2000000000000000000000005002082010000001500000000000000) :=
  ck 12 "DytKcOUrinLJ8YmN41FlynGl5ZJmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_4 : C (0x40000005000000000404000000000000000,0x2000000000000000000000005402082010000001500000000000000) :=
  ck 18 "Ujcwx0sucZXGWNTjQ+JvJhtjGsaJ43lSU5nDjYyvxqKrG4xVl8aksuVMq5McOyjPkWypyqR5J2GxqfGVho+H5DXGvJjTjTOUcsZeGynRS5NKs40W8k45NwukzlG+JZnGZMyuUXLw2k2HJsO8ZVlLJbHOF5RZ41R+NMpSbjjS8UV0cq2LMniz4l0OycjpjOxON8ONUcYzjleUo3h0pnDlcyY0s+LUxYdkdw2ixuXJjGxeTTHDpNnlGxn5MXKZmxOlVZRynh0+TMrDbDhuD7KM2LjY3lFjZcS4zYzTDnxlKyp45NYvDo1k1oXZyRycqbjOUc2TMq/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_5 : C (0x5004000000404000000000000000,0x2000000000000000000040005002082000000001500000000000000) :=
  ck 18 "OYY5y2RtHhl5UrKeLGxU4uR3PJMqXJZsWbjNMbKnkaZjybDbGVsbk0LYcy48pKxvxh4uR2NRcljTmZUxp2OMbLN5MzJ0lieOPI2yFw7nI28LkcU8Hm4WHLHzOTLMPiZxkxuyyoyxs6TxLkz4dScbyMY4fFnJ4cw5peUrJxOG5LLv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_6 : C (0x45000400000404000000000000000,0x2000000000000000000040005002086000000001500000000000000) :=
  ck 17 "DlcPMaSsM6N2Kxp8kbOLC2uGw6XKbhXGypNM+NSOXw5E+DzGyZ8Ss6M0a2OU0kzsNuMk5lcjcOU5ZXlMitLjPKk8NGrnKHZLJnMW43yWMzg8dpHTX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_7 : C (0x45000000000404000000000000000,0x2000000000000000000040005002086400000001500000000000000) :=
  ck 20 "BKjaS7E5ahnjI8cOxToefB40ymmRvHFOXjGTypZxjU5cbxQ4+RyeTHCeWJ41Ymcy8ZZY2RvI2JuVK05Ujl3DuMxOY4ryo0px5hybMa5yLO4XB404m4Y3jKnxkNPJHPG5TyluGOPA7De4rGypTOMmuw0y2Q7HLyo2TTidK58Yc4eTYXF4O0M5cY8ji0qj5ZT5UyLyi4dyOHMyeNHk8VZR8kuM5LGxxm8Mo3hO+KPMSsXHhWyzhbEt3hLlyi/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_8 : C (0x5000000400404000000000000000,0x2000000000000000000040005042086000000001500000000000000) :=
  ck 18 "FyRucpOxpZNWDuXC1kwufKLTkZsNzjTB/CHeSzRlclLxPhM8qD8orPjJkszk8nwx41SWuDp0xallONnKNjnjIuchfKLZGceS0po+LeMVxjMa43MY4zkcniZcTlxmR/DJw54zG5TjT8UrYmeQzbJk2Xiso8S5SnMN+NMTmNnB6MnYPR4sb5Sjxhly8oc5TLlVw7PKkNtFl4zGPGTjHixrxqTJw55NK2Rc8Y7lHMaeUxpZTsZR6MyvBsbk5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_9 : C (0x5000000004404000000000000000,0x2000000000000000000040005042086000400001500000000000000) :=
  ck 17 "DgvOJ8jjS4zjVlSnDXLg5U2NcWFsX8rJiZeB4reU8ZkrJwvhxlOOk5S8kuXHFZZjG3hcHPJYs45VSlnGV/KD6JRtPGZxVrko4xtPJmcO4cY3DlY3hysXScNHlMWbkfDDzmZMsc8JXjHiuTMbKm5TLLkZbxmMWLy5MxjrLks+BvQ5w5hXGXyHJ4dyGXhXf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_10 : C (0x400005000000000404000040000000000,0x2000000000000000000040005042086000404001500000000000000) :=
  ck 17 "OmI5PSHqPxYzI5ZXjE8HyNkyeOMac3GON8TozDo1k+LMylymck3lOGXOI3GsN2VMOYnxOcM58YtMyi8Z4xxleHjMjK4ncM5xlWV4LOcSrO8odinkeHKyY3OUxbGlyWkzlXjDthypozxuMOPJjTkxz3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_11 : C (0x400005000000000404000000000000000,0x2000000000000000000040005042086000404001500040000000000) :=
  ck 20 "CsyWRnxo2NZYzGy5K48F2ixY3Hhym5KbK8plNhrMy2MZnOUw8eMxxmM/C04zPJpVGVeUcZng7D5NMdwbljGuVLiPMnJZw5Vl5J2UbEbJp2HMp2MylfFqYeTkz4OiZ8OOYaljxdyRuNjyaZk7iaxmcWeRsY2U8mNlg3GtyY2M5g7GeK/I4yXkPZUm5TJ4ypLcMuy4c2JsxsZYryU5o0xdwupYy6Sks8+SPDjWSp3DC+F7AvhuuMPC4vFMcbl5Rxo6dyWRzDs5HBuTcnlKjytjLI9DY3GNDsbylRnORzyaDpUnz5HUmcLWNMb4cPBnska8nGNWlHmJy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_12 : C (0x5000000000404000000000000000,0x2000000000000000000040405042086000404001500000000000000) :=
  ck 22 "ChZPYxuUY1PJxMujjGd5GxmXGKecNqFvhyZVNHYTx8ZZlVljPisywuTFuXKXhH0rLKVkPWXhnD0rIbuRtSpZlxqMeHHKaXjND0Zk2yjipc8ZjnknjFZjyN8Zjh5G1HG4yk8PGwO5jPlSxrRU5sxOWcWMvJlWTcVnlFxmVzKnxD4srMNsqcRvisWHcpLZyOZ5Ry8aSzFeSeMxmLyq8M5OVLDsY3kbJG3MO/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_13 : C (0x4005000010010004000000000000000,0x2000000000000000000000000002082000000401500000000000000) :=
  ck 16 "MjdDWZWVg7xmZk1Ypx5VGri0auTKsyjycLmjZ5MOlTyZY1PlMWzTKYfw1FeUeYxpzMjaK2T5RmsltK5Rpxo/BzYx3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_14 : C (0x5000010010004004000000000000,0x2000000000000000000000004002082000000401500000000000000) :=
  ck 18 "BHwdMa2F8obkjc5HcpUXoysMz48piZdkrNhpxnJa8OkrZLilGuyleRcPh8oy5K6MGnMukOfE4yZvkmynGg3caPiWcOXEucmsT5Gf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_15 : C (0x40000005000010010004000000000000000,0x2000000000000000000000004002082000000401504000000000000) :=
  ck 19 "BTGVnJyZUtRrGcxpT4psZxpcpY+RcZyuHcYeC8R47YxLPjFzFYc4+StHEbxOXweYeJxuTyUVypxWVZXk1SM7MYn5NFlxyeDZ3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_16 : C (0x5000010010004000000000000000,0x2000000000000000000040004002082000000401504000000000000) :=
  ck 19 "zKOPCnGjyY6eRN8plTHDTL5NXDaIudic8pQtjNzkOXLkbSTleNKi8VT5NDZysqFY+cmVkuNLyRd8WLRmuVHkjw8WTi+THjMzM4NZiucaZMuLXlEeVOUfjRzJjjmNDzkpOw9inPGTOkxlybiyjvIVc5NlFllj5cpG2LMcO+RyrLFONY3KScrkdNh0vKTG408pH5D0bGXGVNkzOONGPcWYbiNsx4sxi+TymOTG2VJmuU2GzFlafkPJcYsuxRacbk0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_17 : C (0x1005000400010004000000000000000,0x2000000000000000000000000002082010000401500000000000000) :=
  ck 17 "CpnSZOV0o0xrlSryhbLZNG8LodxYW5HKxj8Y0qUdGuXFks5eLMHk8aV4azGN8MeDpeSuFyxxnyjSpyNyl4y0rMZ5MxsTo3Jv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_18 : C (0x5000400011004000000000000000,0x2000000000000000000000001002082010000401500000000000000) :=
  ck 18 "G0zGZkWzyTTMuUlnOSZybG8aYtDjcayXjMscOZ4x8ZONMsnjM8o5SzhscuUcfJZRy41TIPSeeLGPKk+UOM8ai5NwvjGca8OLHHhtiw3Kml5UbE5mPHJWxkvkxlw47xoXYeRscpZ4scNlx4xyqpfFmMyxjY3KnFinxmY2PkbDmU5yPkcbJlk5w5M/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_19 : C (0x5000400010014000000000000000,0x2000000000000000000000001002082010001401500000000000000) :=
  ck 13 "Mq0sNZVLOGydId8h5Q8nHhrMsfFZM5GzhbyOjHHLjYTPJxnjUaxsOv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_20 : C (0x5100400010004000000000000000,0x2000000000000000000000001002082010001411500000000000000) :=
  ck 18 "BnMsktlLymR08plkpyPGjjxZkbxpXi0pqWysuVSNnwcamYznC41H5JzDmi3I45ZSTPyWZjPjE6ZVF8pxG+G1KyW8jNlVGPiy4dGHZeDw+SlsHy8aozlYylxrkeHHGjeSbQtyos4fjKf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_21 : C (0x5001400010004000000000000000,0x2000000000000000000000001002182010001411500000000000000) :=
  ck 15 "McOXDR8ZlwTuS2HygvKyM5PhxuMM54tHC5yjY5xNyaY05Xyo2K2Mk5zhbRyxnJo14ZcsZfIuVYmXDcZnJcjk4+UYfGZOVeNDv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_22 : C (0x100005000400010004000000000000000,0x2000000000000000000000001002183010001411500000000000000) :=
  ck 18 "MxXDYjdI5njPGqcWUehxyxlqVeTI+Uk8q8OSmc4rSxsbhyasaUdzE5knyPk1SHyZYzw6fI5YjeReRyl4zKZxmmNxsZeTPJpNkymcpuDy4xnKqlXJTk+VHGTM5PGkeeLUXMLY8OXGmZ4rF0jmWS40zOTLjMs3GljU8mNUZ4zKXyozjZPGg8z8qMN4tZM2KsuMobxmZxpypp5DeTKccri0ZscUs5lcqSzRszktjPlKZPIzOyo7HJf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_23 : C (0x5000400010004000000000000000,0x2000000000000000000000101002183010001411500000000000000) :=
  ck 17 "SWPE8LOST2M0PylMquTZLDxTljzxhdLjGbw2YnYT1GPhw85Q2dI42cmVjceYtKJtrFQvPFpM+MZPKZjOVsZcmlKXnIejS4s8aXxNkzhzlFcsjbYcV0NkuTOkbyZuMTmXFnHKlkxzkfjMWbCtljPGpSs4dJ5TcakY+TScZWeMsPJyxqbxqU4ZyOxbCuWT5HDeUyssZcacZlcr4nKXKxayXJlHKZnlcHWUroyPGyymPkrGXRWjXiVnGVjOM88ZNmM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_24 : C (0x100005000080010004000000000000000,0x2000000000000000000000000002082410000401500000000000000) :=
  ck 19 "qsjHPFwuyG05ZTxZWUw7LhccyeMrGsa40xozlK3PFOZLLjGydknKLcmydhslTxqxWLbjJsrYxcHy8os1hptGO4nLGuHkZaWylnidFpcrDpLKd8alMcY3K4crBtnlDOKvOTIt48TOJyriniyHyaVNjeJcobONOVxlYznhynE8ZVcVk5VKz4bLDyqyNnGlM40c+UWTONPEs43DZT5UcwcrnDR5D2Xk0pa8mYw8l4yMzw6S/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_25 : C (0x5000080010014000000000000000,0x2000000000000000000000100002082410000401500000000000000) :=
  ck 20 "BTRsOnLKjWVjlUXxWMrslHG5M0aHx8mmK1GnGY+UtxRnkuHS4c0ya2KvKTHizDZ0jZh5Sz40WJ8ci2cVlPjRhsz08LZljk2U2TTKnGi2ZclSmc5K2XFlS0uxsli2LleKcplxo4psvJVivik2Y8sTlkpzs4wt0cZTlzyZHDuky2NI2Nsq5MY7OUbZGcZlxG65RsVsjmY8f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_26 : C (0x5100080010004000000000000000,0x2000000000000000000000100002082410000411500000000000000) :=
  ck 18 "BXKnGjyYyvGaG5Uk8Y88HWZky5MTxeMcxmyifGsorlH4SuyxlOYx58ZU4xpsuS0vFljkczGU+UlzKOZL5Q6w8aVZlH5KcsnFlOcWVcpU5fJFzYxuGccNuNJyZxG2VxlFvksWbKaLyVpcqjky8ZljOYnJ+HUZ5Uaxw5caOTMvDjLky58iyrKcxpl4smnjLRi1scqLmyaHllicrDPeScObK5DcNaxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_27 : C (0x5000080010004000000000000000,0x2000000000000000000000100002182410000411500000000000000) :=
  ck 19 "DMHanKpY0dxTOMx4eK0y4pw/JbFhWcWNyVeXE5aUyqeMmZM+GZnKNjdI04nK8rjRybCuNclM41KePGOLOXkZOyZnYsckjfGjVLi0OM8aPw0p43DnyOR4juMXFbC5w07k0eQ9JZsMeYa2yLsnlNMxmY2VQ7lSdhzypjZPGoPMpOxyWO43yks5jRbMj4zE4djyOMZzyVZZXEuM6LPlMyVxaOcVaJXYeKfkzDHS4fDHllmiyN/KqlR5LI8plZxllOMxuMY3yeMaxWbHlFwfGjnE5lY4z4zLJrGUucThyU1mi8VnxqLjJrjJZTZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_28 : C (0x405000000010004000000000000000,0x2000000000000000000000000002082490000401500000000000000) :=
  ck 17 "HMslalycOS8o5Jc4Y8ybFyblcjY4xZbktJlyk+LGyyPJjWM0fIx2U7DWG55TKlyZnGnyOVjliKtjsJ2Jlzl40eTGZjLyWNWTTLxUWXGnhz8Zk6NUcnJjlk+SjTxTjxKeY2SvjHGU8LG4x/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_29 : C (0x5010000010004000000000000000,0x2000000000000000000000000402082490000401500000000000000) :=
  ck 18 "CrJxZWcWNgvOUOG1y8ZjUpjnkyyqinfJWkmV2RmXGTJ4tw5fJmGc40OxjTcuNK40lOMfGZuM0xcozsjjHPlKyypONnKTK5NPGN5RmU3GYylucHuTHFlTlnEs1OUtxaLNweTxpYrYp0ac58Y2Y4eSNnjFOF8pVoy+GWVxleMspi8GfixsZo1zFcqNmcOo1yljv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_30 : C (0x2005000000010004000000000000000,0x2000000000000000000000000402092490000401500000000000000) :=
  ck 18 "MrRZOHxZknM8o2cOljHGnkw6cZPKbhzDnKxawr40nFyWWXxhy4Rc82VQ7Kzklc4uMbKZZykyj7SrxaNjGssjnJseVDpxcuMbOMcmZMrk3GT4dSo8TmsOZw0dJuPKM5UaNn8qMrR5GlPC6HeNUaPGcZcaYbTH5Ro4y8lmUL+SNyZnFcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_31 : C (0x5000000010004000000000000000,0x2000000000000000000000002402092490000401500000000000000) :=
  ck 19 "DMmo1pTcYs5SvFmWMyo1yNsNk4flSsJ84tSTuKPC8cxajcZi5OLXDyTeLQ8o5co5GbitOYzSw2sjh6Nj41Sco/DF2TJjS3lUt8THjYsOcqWXlGqypk2Ym4rGdhvKZmLwxla4lxW5LHM+TJmXHB1iXZN4sVnEujww+lVcNqTkrxpcS2VYx2LMY4rkyvh4acjlnLxobWVJo7OVjFy0q4dMZsr5TMK5cymUcjXKzJbxo8aheZOJy4m0yabxmkPZZVisp0p5LKY8n5TSco5kY3krjGcWjzG8hmfBlnGPlLlcVpmKzkrKsnkbMpWPix/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_32 : C (0x5001010004004000000000000000,0x2000000000000000000000000002082000010401500000000000000) :=
  ck 18 "FC6lUvE2ZjUNvKmVJ5itizGsNj5HSZJy8H8pNmmNZknMbKWbMZzjMxjtE7jI42XGxZsPkWNMa4XjcVmVZVxli5WTU+M1KcmS9DOcHk5XKobYyuXKOfGHpOLF2MWotPFuRZyWPhynHOMdHDGc8WNnhxw9DjlYeylTxU41R3C42NGuOLlMsvyYPDcoap8ph2TPlTJzDVl5RNxsajZ5MmcZnJjG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_33 : C (0x5001010000004000000000000000,0x2000000000000000000000000002082000014401500000000000000) :=
  ck 18 "DyNck4ZsNuNRxqsvMTg9SNxi8Z4mcbGONZYnj8NNGxZxaWZRuPlHFo8welMr4Y05RvGNcUfxo1Li1LiXKZZWD0ncM5SW+UPKNlcPirRmNslpNPIs0qni+HcWTGZnlHI3I2KzypXlMnGNl4nGw2OHwLpcfI2McbOQ+JnGb5RyprFbFi28oeM4thlnLJxY2Mb5JyaOcmPGorsWZLTw2M+DzJpycajOcG2lk0+LNMTkp3JkuUzlzKLOU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_34 : C (0x40005000010400004000000000000000,0x2000000000000000000000000002083000010401500000000000000) :=
  ck 17 "QbiU3OF08jLHiyLclnKcjFuNZ4clw7izGbE4zkrPQ5xjoz5MnJcrJjPKVl8NinhyjeUnkdJs4XSjw2jU3FlJ2fEzZMeZVJZyleRsPIrlkzK048Xg4fJo3Dv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_35 : C (0x440005000010000004000000000000000,0x2000000000000000000000000002083000410401500000000000000) :=
  ck 19 "ZdGHGyfDacjOPGOyWORuypmUyxrjMY3lVxpWS0bw1llpMxzOUxy08Oh4dI8TOXjLjZSo/DLQ8jZcWw+VYzS5C5xVrKlHOZSV8acmovxjONOMbjSx5LMM+I2OPk0djHHJkyrwuJ/A3jZk4ZxeRlZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_36 : C (0x40005000010000004000000000000000,0x2000000000000000000000400002083000410401500000000000000) :=
  ck 17 "ScWVzGqkc4zwbQ+VXJOTDo3LJ4x1MmFxPybFl5RrJuHKcajTnInWVLZKbw5ZUV4Z1h8amWRz8VpOHlNI3lFynjRMbnKi2HYaZZNX5Dcxw3DlG5Ni1k/C2NNlSspONjxjjPKPhxbKOjWTGxspuU5Q7PJowtjc5TGx+Gywc8M1lF8U6lcM5OfKLD0l5Ng8Wch5xY8OlD4rMbGzkZ8ZTi1JfkZ0lWNYc8mD2hy4rxoy4cn5IulDo5fFK6NHCuTy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_37 : C (0x105000410000004000000000000000,0x2000000000000000000000040002083000010401500000000000000) :=
  ck 16 "UZycYuHk3GVHhy4ZWcZyUuVN4ksvHKTOM/JmK0OdlJsW40fJjhyU25RVTjeTTlKsnJljMuMWz4o7D8TlG40LOidxZxZlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_38 : C (0x105000810000004000000000000000,0x2000000000000000000000040002083400010401500000000000000) :=
  ck 16 "BGDPHzDYWnY0Zy4K48HfCsuJLeUNkdlcpnKY2fGJ40nFaco1xlfKpTklWh9DOlh5N4xyxaY8OuUTnJnGcxis43JslYvkcZNWw/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_39 : C (0x105000010000004000000000000000,0x2000000000000000000000040002083c00010401500000000000000) :=
  ck 18 "yZxo8WMeNxk2MzinlE9G4xU8OVYtw2UzDZP8UZ5TklY+JsPKNLiXjJxsfI4nYeVhxLxtC/iqbHJi0xnG4zkzHPDaONeGzCzyaHhsuPGpw5LO4ZccNjSaXJ5UrM8mWck0p5yjjWhWnKeLl8mpjFybJizORqbPI8ZnlMycZnFpHjUuXDlU4xt5GyxY2UW8SjjjovyZjWVOVTkqVnMfjHKVyReZU8pHlRuRuMsnxbGOTinji0rk8NOWlThtjh0bjSpxs0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_40 : C (0x5000010004004000400000000000,0x2000000000000000000000040102083000010401500000000000000) :=
  ck 15 "HK0pyoXMp5kTcZXh0W0sj8OZOGyuMNsWXHiZcNwvGblKNirxWPKU3yYuTHF5RsZybE2ZPk0zlMsqTlaNxmw43JvDZmE8aOxlyitmeUZm41JHrJU5cjl5HSyMa42cxjjRyssef"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_41 : C (0x5000010001004000400000000000,0x2000000000000000000000040102083000014401500000000000000) :=
  ck 17 "rMWspPMpHNGOYvOLOSeJyVsjmN8aWTONZVLZQbyo2PDHitH8Y02G2jHpKZxqN4w5xaTLHjlHM8Y2VeRxcF2Yzw+MbMo2LL8ZaHKyU5x5DsXOMxPKWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_42 : C (0x5000010000804000400000000000,0x2000000000000000000000040102083000015401500000000000000) :=
  ck 18 "UsMuOMpzxk5LlGzyhy5JHzlLPJqUsblMmeM02MyTmkrnI4x47h0cqy8RdjWOGtGmLcOnORybGxpxm5MmysLmfJWG4XMjxuU40WHssblHHGNyY1I5pV43kTrJjNjSi8OU/hxrKONosvFOMeNG8ZkuTMuLsPkmXGpw08YsO4/I6YPFN5NLOU5I5yyTnkxXJcmbnEZyxl5TDnkpmN3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_43 : C (0x5000010000004000400000000000,0x2000000000000000000000040102083000015c01500000000000000) :=
  ck 18 "bIcvFllYrjyHGo+Js4Y80cnJk4bS/FZWLVONLTiyWzlMxrDjD7kqyo8La5NLC8yZRbmeMyVpw2TcjsaNk06ZSz4cmxlmM3DOmZMvGlkzjPJlZOMcaY55NJ/Dh41icq5SyyOw7KlnE5kdOUa+SclJ48M5xjY8sOmj4xmNxmcWUs5x4LRuccXMobOjNxi3JpZpUnidniVxspcjllhvJmZhcrkzcpZZUtOTTMeUnPKaNYdONXGk2TMuMs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_44 : C (0x50000005000010000004000000000000000,0x2000000000000000000000040102083000010401500400000000000) :=
  ck 19 "FLSsrSi4lx4xW4xvGaSthtK5cGmZxrk4sOcY25GbHwxjxivk8mOOGzxlZHLKWOUvHLjUnIbZjG+UnJOU+SsWzKxJ5kdxlWJ3GLJ/KhtiXkdUPJWYp5jR+JrKsnRWR0bYfkOYuUcs8ZOyNJnL4rMxZwcuUc8pTlYzjHkqdyqOVlWMxtyZTluS0NlxlyY/GWOZY0ynHlVkxzLKmXjKHsridKZxqU5jnFPDNkrXJlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_45 : C (0x10000005000010004004000000000000000,0x2000000000000000000040040102083000010401500400000000000) :=
  ck 19 "Gxcpjyo1jjOUzHhjp0Y1nxo2TlUyc4dNLFys4dFwzeMxyWWVyplNY3jKW0mWbKuM0bKlnGymLPyMZ6WWTYcbh2SxcyZ5HMnxk4yeNGxpcaT4cW1kmzLkynklo8Zw2H4czKZxNXJTY2LyVjk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_46 : C (0x10400005000010000004000000000000000,0x2000000000000000000040040102083000014401500400000000000) :=
  ck 18 "EyzGi2yZi8aR5ORtmUsfFOSy5HixuZQ5WTPK4zJxjx2DyyzFZjck5LOVcaV5GaVyqxaaVyiuTclfCuOTE5eSZcZXkjsya40m1yZaTQtqPkayZU8jseFyxrDuSnLyWOMx5UY3HHk5LNhsPJNwzj4cjcozfGlGyPlK4Zy4cyxOTw4t4rGZivDob5LQuGPcF5w2ZOeFo8Zv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_47 : C (0x10000005000050000004000000000000000,0x2000000000000000000040440102083000014401500400000000000) :=
  ck 14 "BXC4nccNHi2S8WQ7ONRspyfFqLD5TKnMWmXhxtI8WPE28pi44ZyovG4N2MW0mUs88ox40uLJxY4s8ZpOM3yOUynkstjSsZHkd5YyXKR4zxmON4WifFxmMdi8NJ5eLJWOLyllwxx6f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_48 : C (0x10000005000010000004000000000000000,0x2000000000000000000040440102083040014401500400000000000) :=
  ck 18 "qhybkzk41GOxcovhyaRtxpXiyPh0llk4rPKSNxPpcTi4rNjOMcrxoxXho+VF+SzGsNbGsMbjLJ4xypsvJaNnIrlmG4xtKjbliXeSWVyllFk8fEcp45Gxw7xMbLJ5WNfGSnJuVLiRtlcaSt4sjWcHnjR0xsaeNROjXKcY5KlxvKOUzuLJaxyZPE2Rcp8NbJSL4bLjG3EuHG4cb5UqWLNZK8pZmSVcXjKrjMY3eLGWNwxXD4rxLpv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_49 : C (0x4000000005000010000804000040000000000,0x2000000000000000000010040102083000010401500400000000000) :=
  ck 17 "yNsbKOcOUuTK8WpmNM0blg+TSpXLhw58NljSbLjLJnG4dTGrxplMa4cbhpw25NSycWnI3yqlY2WUycOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_50 : C (0x4100000005000010000804000000000000000,0x2000000000000000000010040102083000010401500440000000000) :=
  ck 16 "xM8ktOSy5knJ5HknxlkTcrmUczyY1kNynk3Kk2NOTSf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_51 : C (0x4000000005000010000804000000000000000,0x2000000000000000000110040102083000010401500440000000000) :=
  ck 21 "SssqnJxjY1i0NuDOZXDZhrOXJxRrGnjLG4yvCnDbFrlR3lSpzh1LJkWx40vGjTjivFpVMucjZOPg8jbFvBqZPGlS8O5Rx5RWeRZk40yzlcZa5UVOMx8ZmhxdlKnyGzl4rJmyWyY8WplLjR8alZcVpOeDY2pwdmU7Gop2VDexTjfI5ToTR4Zy5yjJsZ8ZWZKeM4zHLymHZOeJyVxTyZjxpMPjRVvJapWKeMbeGxUeOTGcO8UOfKTpHi3DjZR4tLeK0ZXxYqpNxYbM4zcuUnjQyzi5NyZWWTHmKsr4THh8sOOVMblWLHsZGazhbit4nMZxacv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_52 : C (0x4000000005000010200004000000000000000,0x2000000000000000000010040102083000010c01500400000000000) :=
  ck 18 "BlxsNyyTaWo5B+DzkcbGlNlGc8aPyLLitGeMlzjLLcmOGuMXOGW0uMypN8h4s2jFmdizOTcmDjeM5MnkceJy3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_53 : C (0x4000000005000090000004000000000000000,0x2000000000000000000010040102083000210c01500400000000000) :=
  ck 17 "y0kuJeUyO4o2jceMmy8lmM2RuNZSKvOTKaM8fJToPD4wryj5MjZxpeTjMZTlw3Lw1pKw6cqlnkrKpmXKbjMmYs8nJuHIcrfGTYPSuTJXinKPKZ8ZD5h0mXmKxpRvGynjUPE4+I8pxcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_54 : C (0x4000000005000010000004000000000000000,0x2000000000000000000010040102083080210c01500400000000000) :=
  ck 18 "VUpM1h5ZlMzyHYdjU4tymY1yqZcmkqbkeEnPZGcWkfBzJ4s+GxoXlxqY54cymXMY5ylZY02TY0d8JzlZVHlE+TIy+Q5rKcmNyk46OS8WZMmb4yWUpxuXFlHylZcNsmTPw5ZWJeSyyqcuNhmTZjL5RspyYxvJlG8GZydlOMl+RbLLJxlkp8THjWM08WZY41i0flRbLKnKkdmcaZLZS4ss4qyxvI5ZGytlSqy5HTypM4s2Msr5TLGxmlOJ0vC48UrlPItkNcN5G/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_55 : C (0x1000000000005000010000004000000004000000,0x2000000000000000004010040102083000010401500400000000000) :=
  ck 19 "TMNxpcNlkrxK2NzFpcox6Up2ZYmjypuUtjYsVnKVsso2U4d8RuVNkqXMlpnizSlc4cmnYtIrlJtlXGrhxrSpxypqcjHjjVPw5ljOJyseWRmdK4mbHDlcpYflRNxlxmlHxnGZT5NHHKOVycamZNyZllWLg8p/JGuLpLKuVSo3KmH4ycmVeUxpXJpeF0keJW5TxnjKNnMNjk8ZWkzYsbYz5KjlWJmfDlxnIbYZ+FTcqpZ8OJsyuJzQy2HnhxcObGeUY41LLcmifGLjw5nlMxxWcZlcjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_56 : C (0x400000000000005000010000004000000004000000,0x2000000000000001004010040102083000010401500400000000000) :=
  ck 18 "DDwncjpcmMuLTHlUy4tjMbFsWVeGWNlTjG8NnKZ4paOLR3Jh5Y3ypYzWNLFWNOPBfGcOfJUOpceM0Nxo+Rhzxo5cTWfI5hzS5NKxcmXiacsZS2VeMplM7DpNjPi0OR28pTjKcuMjsyPJWxoc4q5R8mxHk+FXFo8lG7FnjGyY5yY5xppXGku5UZlw2OU8pjU5G8k4s5HMvGJy2VMTnK5LKcbkZ0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_57 : C (0x5000010000004000000004000000,0x2000000000000401004010040102083000010401500400000000000) :=
  ck 21 "BpsaM5ccjhys5M8mY0rKWVuU0lTsWy5THMWeM4ysM7SOkt8ONjWFxOeMzLhcuTJnlHLCmyzGPk0ZzxlxLOTxhbjjT4O0rJpxsWk1xmNjV8VOG4sbFl4zK5UpxbJkbmVxZHPG4tKxyGzxNyTl5K0cWPKXI5TVi8lqNZMc/GBfZMnhnDm4ypPMYxzlPiZSvKcNmWPyaFXio8OPg0+Hixc5HFnJxllT5TUOLZyjbGJ8pUZceU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_58 : C (0x5000010000004000000000000000,0x2000000000000000004010040102083000010401500400004000000) :=
  ck 20 "E0snHGozIx8ZeQ2ToncZPK8OMtio7GMr5RrhOxpG2WVyNmNlTjZFuN8WjDxLaUfh0w5VOHPyhzFOaGzK43ih5cOqK8mg8/FSzLHZWWWVKaxbHGZWOM+MnGxsqPKmNjnKk4tkxnXlLHGHxVizjyoeS5LNityaNkN5Kz4xymylpLKxuHJfJapMxvIyzjVbKlpRuM5Kn5JjzGZR8M5ZykpOeU4XMrjPJovJjirOTOfKR44y41MsmeS0WNzKNY2WSlnHyYc+Rmw5TuTI7lNSypxxpOTOcWKvDv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_59 : C (0x5000400201004000000000000000,0x2000000000000000000000000002082010010401500000000000000) :=
  ck 19 "o6TPCzM5PJLZGycaeM8Vix5K5MaU8fI5RsNnOMpsaaxo2ypYz4axsalhzychrh5MvDo2N5SyKvM4w4zylxo/Klh5k2Uk7Gp5Gs5U4tGXDPjRjYfFmZsqVjZjTw2U5uM0sYzxk58TmNKjbC45YNz5Kly4yc5KU8OmMzONSm8M5XFOT8mi2WNlU5RxrDaW4syZOVHjeNMWVkzyNx4xjdIzfDJZ5NkzlMZsmUeSuZV5M1JmxWNOU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_60 : C (0x5000400001004000000000000000,0x2000000000000000000000000002082010210401500000000000000) :=
  ck 18 "D2VYeVGrMmbkbI7Fj8NG4suScYq2U8pnKM5VlZUrK+SscU5nIx5LeNMxyZxTjjMuU05WNyZqXGkxnlMzjMx5VGt8mpSzjG5TKbJsallXJmHcZnjSrMcYzh2Nw6i2WeM0zGWLllypWVxWUsuZ4xyNcjTpcZOcpjHKXLmHMeTGpybLxljLGLz8MyuUpeLTKk5yHlxmJ8VJuGc+TLJVmRs5GzPJmXKoy3inLKMuwrk8OJ8Y1f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_61 : C (0x1005000400000014000000000000000,0x2000000000000000000000000002082010011401500000000000000) :=
  ck 15 "DQ8qnI4zyZk5MbmNMos43Sq8qHZRm4l8Y5jlic5VNZyk4w3JuTkv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_62 : C (0x1005000400000004000000000000000,0x2000000000000000000000000002082010011411500000000000000) :=
  ck 21 "NLKlxplonRnDypsZ5HNKnKc5RsVmNzg5Kb5UZ0dHJmmPFcajmOMx5w6G8pS5mMuNRuRscvlVMom3JLjxh4njxpTjKV4xw/h0cZyo5XGWTGcrxl8ajVixsky5xlYdh0vKTjTH4bDsR4meeRZrJTllyR28jM5VjFnjWVhpccOeGNxc4swuPJkuVuRlktyjlsY5OUzxY5nlSZaVymNk4uTJ5RyfJVY0zHKdkWzyixuT4VcayyaNXxmZQbjspXKWTeVHI08Ux5M5NcljWHOU3jMVis8pjjM3K4WjxcU1lLHsk1MZ4x5TymGxjxY2xpxanky/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_63 : C (0x5000401000014000000000000000,0x2000000000000000000000001002082010011401500000000000000) :=
  ck 16 "RpxmU9FbGHktJluU4dGc4PLHxo41PIuM4yyTxqky2HR+VyWmVYrRzjKypWVhsvjHDY2eVPJo1DsmxpnjNSpxnhW0Lxm8ZB48mpUbZU+GqPDNuVKcmF+VRLnX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_64 : C (0x5000400200014000000000000000,0x2000000000000000000000001002082011011401500000000000000) :=
  ck 18 "HKyjxympcmOixzhy5GxnlM8HOHOUuUuUnG5SjZGeXGsauSGzlxjjWfGmQdsyleSPhm0jnKS+Um0NyrGYtjZzHjFzGk8yXJsH8jmZMsqp5UeLLLFjxy4xypskyuNZeRxeUsvGhy0m4yxXYp0cWbKhtyZZNjVh3lVJoyvGTmTMflHJybjUyllxsZPJ4h2snKcJ2pNOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_65 : C (0x5000400000014000000000000000,0x2000000000000000000000001002082011211401500000000000000) :=
  ck 18 "WyXKZXKScuMncOkuSxxuMsyjypjlcmOR+Uouxa8LHk1kbHJLsOnJjjeDxOLxmZk/DScLyH4NsrGZxaT8Y2MXiy6TlNFTxpxnGjUxaTeNxZjQ6xsmM54xxbcaLaUqOTxcp4yqZzxNOLU2NFeRzG3k0Zxp8o5Mp2YlsnlKcmjaUzsaUsW4zsjlGx+UweyYnkxbxjllLLjGp40cqTnkz4sLlxxWlK4zjKeM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_66 : C (0x5100400000004000000000000000,0x2000000000000000000000001002082010011411500000000000000) :=
  ck 20 "BGjyxsWTifGZmVODjylZXI24ZrFacZLl4yzGY1L8Q12NOUrlRyuSxsXLGsjWLlYm3jNE8ZpMzGmTpxitjtyZG5jG+McxcvBs2D4aNxUmzyjO4wdoOdJsuHLZNcmNOUzilzG5G3lRZ0WlLkLfJjCb43GaHQ38qYsW4p2KVyWTxPjI3OOFzDZSrcWlSZafFZZw5rkZYzyaLZRuVKyflNE8OnJVpc8OWUXJZnKTXFo5ZKnlFvjMk8SePGTkuTHJrkrcYy44y+Kw8WlG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_67 : C (0x5001400000004000000000000000,0x2000000000000000000000001002182010011411500000000000000) :=
  ck 17 "EsqUvJjjYynGeMnHJZXlJN0sON4dTTKV8LHONLhsbitKcy8ZTlieRLrjSrxmpRw+SnlJlrGzJsZNZgfjUqyvDpY1FPJmyVPlFxpW+DxnFcmyY3FVobXGk5NkrJtyanwth2ZKXThynicm4ccxj4ytlHKxnJZcaWLjyTlYxx2XI45NjZRl2UzRy5LMyy/EXlE5sWnkzGcaWcZ5TJzMaizjUuOT4cbGS2NcVom/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_68 : C (0x5000400000104000010000000000,0x2000000000000000000000001002183010011411500000000000000) :=
  ck 18 "VKRzjjLxaK0blG8WLYF7KPOMpzJ8Zh4uVSxcll8mNKaeUrMZ5cozLHBz40cjwtjleLMpsZyPDpR4sfkxyaZT8alHGpmPiVnHJbGMucmZPI54xV0prGl4yGzxmZF2fJRWbhsysaT4nMVmmTT4w7Gyav"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_69 : C (0x5000400000004000010000000000,0x2000000000000000000000001002183010011511500000000000000) :=
  ck 19 "DDPKVKeGuVYbK4bEuYbLKseGVzyNj8OYPMZ40rGVcVQ7jWMfEs5kzGzGpONli+FzOTNRZlTnG+SZyo2fJM4yMcbmcpjbjSsaZ0XlI2SXLM8LuJJXjLDfKZGnjMnyozl8TURxeK4zxpNHDnF7KZHDnpVYccz5UdJRuONlWNxjk5ympYy+FxyM6OVUHPw5PEeRnk5U/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_70 : C (0x10000005000400000004001000000000000,0x2000000000000000000000001002183010011411500010000000000) :=
  ck 17 "TOlTFpZzw5GeVMfGSuVNky8k0aJ8p4rNMuUtDzhxsmPHKjNsNj4rFpfBp4bJ5DzjHFo+HxNpNh0izhfGrlGco1xeSsj1jLHkycmjTissxvGTk2PI6Y0s8ZMbYqzeUbRyjmHHPxqY2VRnUozsLuVKyZ40ypv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_71 : C (0x100005000400000004001000000000000,0x2000000000000000000010001002183010011411500010000000000) :=
  ck 14 "FKyPKSdY1TkVxbw6TYzkj8TaNWUdlMc0eJzSZZTcOnw0xbBvFj5GyXHK4zFyjk/KOTHDeHGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_72 : C (0x100000000005000400000004001000000000000,0x2000000000000000000010101002183010011411500010000000000) :=
  ck 16 "Kw6xbFG0WuMmXG5TM4yzJ8mMrOUrHFuJy0jjnw1VjMnLksap2SmzId8o0sozy4nkyY8XyZOVi0uX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_73 : C (0x5000400000004001000000000000,0x2000000000000000100010101002183010011411500010000000000) :=
  ck 19 "GNlY2Uk2crMkz4zFzlTHXGlmSyPkbMo5xbGluUrHFcaS5wH2U3hWk5xo45VbFqvKU40qeMnM4ZZxWzjSjsyL43KZplgtmjeJsZmczjLGvJZRRleU4byXJNZWNnE2eKXMykznGUfI3lE1sTxZV8lZNlJ4s5JzYO1HKonLYadD+FnKmPDjOS3DxZlTcpY4fJkzWMrimi8qo8xY3kzRlPGfg9LKVosvKU2NyYzjNG3KTibGneVRnLMNOXJK8mmZxo5HXFmND5SteQ5xbFNOkfJlh0ZzJY+M8M5nGTNjTjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_74 : C (0x5000400000004000000100000000,0x2000000000000000000000001002183010011411501010000000000) :=
  ck 20 "tU0qNlyLZNlcHTGmZ5mUvGGuWVh3DRl4vDpOknLGobxpGycuPjMrFl4dJYbZir48ZjpGm5kbS0pK7GeIrK8eMclxljTxay4xtyI+TjMlZ0LmTTJ/FOTS4bSrNknGpuHMOY8nhrMxjyWkziynZlxOO4tYxrE8mWLcppsNOYbi0WcWbjNJrKbkzPKDtH4cnGcalSuNzGjSdjLLD5VMsnJPkzKx4vyqNLmRZ5YzKslsNaLZWXOU5UrJhzksbORzyR2Xiqpw41wnjM5xOM4dLjPGljMuKyfJYo2/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_75 : C (0x5000400000004000000000000000,0x2000000000000000000000001002183010011411501010100000000) :=
  ck 18 "BsWweMzOI+JivEaZ5y8lSyynOMuWLhynHGcpZpk3GmTNjJ2NykuK5PyZTJs4bJyZkzyZmVHOMzOKzwcuaGdlMsrxjjmHM+KOWw5kcZbw0s40so6zeIvFlbSmTxi3FpcZHHLi2VJcxpZ8mONHHjHZUzjK4spxuI2yPLjSovKcNq5TGs+DycTyY0nljUW45RzPEyyN5w01pHkg9Zc4nLJ8lRniw1cnkzMs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_76 : C (0x5010000400004000000000000000,0x2000000000000000000000000002082410010401500000000000000) :=
  ck 17 "BS0qHaTY8OS4XG5VwdjYy2TG5Nh0xTljxqNlOSlx8WVl4mzDp0jZjWeMzDnNFZUXOPDfFkxni4lxxlypxpWTJZ+MWsVwufClnGTzjHVF2UzGyjjhsjx+SbKHZMyZfDmWXlSsqcmjymxaxmG2HLuHDK8ZMpuTmVHPKM4rMVc5TlHSOfB2ZTko8vwNnGZOWON5Uw54rVQ9jMONh3lRtJw2cR7GN4x3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_77 : C (0x5010080100004000000000000000,0x2000000000000000000000000002082410410401500000000000000) :=
  ck 18 "BE448OcWXFjnGKdDmzI+MZk8o0fkheccp5Kcprxk0mMy55Sx5StJmbyVOllM0qXKeTLHhrSrKZ8aZLF2MzDbG4xxOcqy8NJnThyxw1s5WMrFsprJLZxOPI4rjjWRzGsvkxmPJi55U0bMOcbhqck9Fsi5ZXjMpypWXDljSdk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_78 : C (0x5010000100004000000000000000,0x2000000000000000000000000002082490410401500000000000000) :=
  ck 18 "RsLLYzF2LPDWMuHIs5jPKxpU2Sz5TMqcmTl5Ro5yyZbGG5eNFY40bw5Vk8VmSt8aOWTTmVHKWPkxm5TDrGOZcWXJqVXjKspjycaNyZ5SsZlY8lnGjPyD4Nlw7kyaXDOTZTZYtFtY8pjLOMvGo1uNSi1jWTPDMjU54eLPJxo0z40PBsbjPJlmcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_79 : C (0x5010000004004000000000000000,0x2000000000000000000000000002082410510401500000000000000) :=
  ck 16 "FGycQ86M5WcaHRk+B5yONlnkxxjsU2XyqKrYaVuKPSsHaXGXyaVTkZc40Zlylj4ZYviynI5kcV/I0uSNdkTsllWXJ5Q8nFrjKkzxpZk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_80 : C (0x5010000001004000000000000000,0x2000000000000000000000000002082410514401500000000000000) :=
  ck 18 "cacnFR5UTljPEeZxmL5U0rJsY8Ocaak2U4zNjKl8ZZRyufJo0LcrlYcynZQ7Mo3KU3kxluI9LGWcpjleDmlclynwdlD5lMp4myjypHOeLKXLJcjlM5XwyOsZnkjnhpXLGi6U+NFyjybGyTWjR+ScZPLDONjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_81 : C (0x5010000040004000000000000000,0x2000000000000000000000000002082410515401500000000000000) :=
  ck 21 "UrKRp2VpTFvKZRxsp5WJ1J4ymNzh0M8lpyaNlPkyk2XFwnNl4zRzlHSPI8OWN4bJsnw5HYzHk5SxsM6eVVE+McrJysVZfI6NSaeMWbJNyTOXjJY3KmeDw8fKVjMeLJuC2WGcrxOeTKsM5XjGPFY8pLOLfKpTkjPFk8uNJccWysmWWD5WS/FWUpxmY8oy8Opyh0bk+GybGXMmOD/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_82 : C (0x5010000000004000000000000000,0x2000000000000000000000000002082410555401500000000000000) :=
  ck 19 "UcSwflVxLSGfjMo3FNG4zxlqXlLlHKktxaRuOVypeTGVw5wx4bKfI2LjWOHxTGeTMsaeHJ+SyyMbnDhsxyOPyNxlTJ4O5LB55LTlScmbKfkqyqnI3FozpOXGaSsazktklPORPHSmkfDso5OeUmLxcmfJlHMeNGxxOT4xpy+MsZLsYrg3PFHZKxPw0uD2HlMnKJsn5MYdsFuNMO/FoycyacpZaMW+HQvGkXsWLHuNTwPZOY0Z4cWyXk0TTxWVOVMafGjZk1jRsfhWcmrGpYtw4x8OOeGPRWk/FVlOHjYacmnlFaRuyeUy/JOVi4rJyZ0Vw2U+TMbFeFyObGTo/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_83 : C (0x405000000400004000000000000000,0x2000000000000000000000000002092410010401500000000000000) :=
  ck 19 "FLMnIcY4+LkVZXC7wyk7ksbIvkxsluQ4cc4Ox8lOONxpOXDkx4w8nleUw2PPFlYxc5MmPjUWym4yNyivGNY+JjbQ2NjMVuG3lMcY8qU8ZpNjTyZknGuLHKj8VWTieMlfDlM5ZRfxQzzGlx5OGnQZx2wyzsnijlaNhk6yVzhtMbxo1i5PGZFvg4zynGNZHyOZVk+GOZTcWcaXGcmxk40eSmcyj5ScXHw6YysyssWeM0uSccavyTlRuYsO4cNsbHHKLcNi+UpyPKeMrKmxTkc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_84 : C (0x10005004000400004000000000000000,0x2000000000000000000000000402092410010401500000000000000) :=
  ck 16 "TSWD8oysPjGrDY8Z4yYvyjg+F2UsqnPJORjXiyPFsjy8MrQ2PhyLiO+SaLcZY0s4fFpkpbHlRZvkanNDyhnk18aRl0ONT4f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_85 : C (0x10005008000400004000000000000000,0x2000000000000000000000000402096410010401500000000000000) :=
  ck 20 "ETG5LxsjobypmLDlzyqkzK4eTjMNyPIz5GHKtnLJk6xljeB5OHNyaVw2Sz5NDymLcyo3FeMS45K08nIs2bxM5M5Mw3kzKjXDOniZw9I+JllcaPDbhlczw6HLhyZuGOWcnMlk4x5T5Knhsv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_86 : C (0x10005000000400004000000000000000,0x200000000000000000000000040209e410010401500000000000000) :=
  ck 16 "HKxjlGafMZPB6FeNNJrFeMyxyqTjHxjcouTFviZNcjM8riVrIyfMak5LPypkxyOOeU0mXGVcK+K0k7HGpJnxqG2KrJkXseRXGfEmn8ZlWTG4ZcTkz4cZyHuSlktymlPOUbKXDnjMZynLC5VwxbizZD40MeM8Y58TONOYeSyZ5Jy8ppjG5HGsxzGuLXjTGZM8VlHJluU2U8TolbKnpw5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_87 : C (0x85000000400004000000000000000,0x2000000000000000000000010402092410010401500000000000000) :=
  ck 20 "EmxR42cXJpyTU8qHRlji+HDzhyY8mw7lJxOozyTjymZSx7yY4xxxyp5LK5Mca4qmJ8yyTpHcp5DzDxpjclY4tyU5XJR5F4WsflMWnJlxuGdNGcLYyrOTLMmyuGy1xZjMexjkbGePGHLjFzi3hMzzFyVoPYynypcY5NlS2KqxeTMcWPxpZhceTM/JjY0ZZlTxi045TL4dI6YdjcmFseTxY2NOMtJPymHMZxmZPJ5MeHMriz8NTkxzkyZs4csh5w5TuSVwzxoeXiZk8XEznGjOVKcPlG0bHYZ+SxzGpVsLTlWx4PGXKZycZONLyMXLlTlNxNljcM4ZT4bcZaMp0a/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_88 : C (0x80005000000400004000000000000000,0x2000000000000000000000010482092410010401500000000000000) :=
  ck 18 "CnGS7GcllkbPI0xyXFo+JccmMujZyKzLh/Ji0WVeMZcZVmyZeMszI3DcqcRrjTKxrxS42HyZLG4tLlL5UYrZOck1mUjnpMZ8lOlT8HJbKLdhdkrjNJybjTGLeGxY8M4rI+TPDaYZyy42TT8k44zlJnJKeysmOHxjXlMxlZlyacWTZ4l0c0ZG47izJOfGkNyaj5IbYtlNyWM2S2UmfjGWPLitMbEy2U8mVMfJjh4ef"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_89 : C (0x2005004000400004000000000000000,0x2000000000000000000000090482092410010401500000000000000) :=
  ck 15 "HMJPyh2Q/Kh5OVRkm3g28WlNGrk0mXOMOV8jS40x8M41YrypWTJbOVFnE5M8j5RsWXP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_90 : C (0x2005000200400004000000000000000,0x2000000000000000000000090482096410010401500000000000000) :=
  ck 17 "Zlxo5XMmsYbjOD1jLxWaFxPM5NJ4bOHPCnGWyuNRsePCdknNjiyjNzODynGw1OXlDzGpTzHyRzLKNspZ5JtDxpWZ4eTNC3FpaXGXK8OTmLkzGcbkdkpspzGpbhnHMqTlx4xnSmZHyZS6XJSsblWbKuGxyo0csvGsiuLZPIri/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_91 : C (0x2005000000400004000000000000000,0x2000000000000000000000090482096610010401500000000000000) :=
  ck 17 "FMmlOZxWTh8ynGpVJnozI7SvKOosyccWTcllyZXlRpWGzJ8liuGyx4y5UplxvGTGNyOPksaY1xnksw6Zck65MbMY7yOONjJJ4/xWNYzjUY55MzMbhcnhbMpxhbjOTxqWKyxXlUc4Zy3jNJxsjOcONllG48WUzypGxuZljLYyzL8ZixzjORpxxnkZVxPjMxsk6WVllxmVkzixnjMePGVUuNM5NPKTlZNG+M0nGnI42PlGjR43KOcNkzi3GY2ZTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_92 : C (0x10000005000000400004000000000000000,0x2000000000000000000000092482092410010401500000000000000) :=
  ck 14 "MsxaWVORnlJsxlL4XGM8TpH8plYsO4ZZXw2YeG3B0blUnMlOTOY+QznGmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_93 : C (0x5000000400004000000000000000,0x2000000000000000000010092482092410010401500000000000000) :=
  ck 19 "NMOlxqaNyFp5yWLcpWkyzKWuVTlMsZjycpnDjjYzkfxTqHjOGNy4xsmsaw7kxtSjxbGXJ8qYzYzkynYNnE2ymbilwvyWljS2UjbQ5uTDstOSsqTk8pmyaPixymWHzJo040pcbIvG08ZlLkyq5ZWPk00qlaycVvFZjSjcpj4chtyeJycHYzk5ZPKo2OTLD4yWdcmY0p+GljrGmyZjTyaNU5TlNhscsqvJkZzicfGZHmB7Jl8UPmB3Irn5NQ8Lwx5RmeLL4yyVjcpjOTOMbjMZyuWLJM6XK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_94 : C (0x405000080000004000000000000000,0x2000000000000000000000000002092410410401500000000000000) :=
  ck 17 "HFxybE0x5VI2XKYz8o6OLic4xvDZpUqlhsuPKZ40WzKYt4PUZpxomcbjPJ8Y6Y1MuMbFsW5kzI5j8qiatZNjOVJnC5xYPH5GlOTXDxYPZY0avI4zOPyhdYzLLjkzG0uNJnFZuM5KcqZS5yrEbjZcmZHPkYzypi2D8VY4Y/hacpiy8pOUlysco58LlNLMcmeVyTY5K5TJnKeNHKeNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_95 : C (0x10005000080100004000000000000000,0x2000000000000000000000000402092410410401500000000000000) :=
  ck 18 "ByU8aY1xmPKqMqPNyVaMmcqeNSfJZOTYcas8DbOLHE7hWmU8ZZTcmOXKR4xPcORuUnMpfjHGxZVkw/xmQ+MyZ5SrxG4xF6cmPlZRsxcnkzMalXCsxzkxvKTWNcamUzkvg7Do2ZjMryWyNjZK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_96 : C (0x10005000080000004000000000000000,0x2000000000000000000000000402092410510401500000000000000) :=
  ck 17 "KPB3Gpw8VjU0W5XJxhWylcZXkOzlLJxl5MZysHYzyjbDicWblYxT8ozjJ+TQ43GmyaOUs4sdjM8mHYs4sz8ZR0Y8ZY08Zco+GNyjsG48OozOMz4rHKYtjLyTxaVi5WTTxjJ8mnxMcbGWXGqWw6pM4mdLKc+MVj1I6ymWFqbK3jRlw5xmG2ORz5SxpNOZXGprDh5jclf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_97 : C (0x10000005000080000004000000000000000,0x2000000000000000000000010402092410410401500000000000000) :=
  ck 17 "EM45NMx8ajM0vC5NGnYy0eHGPFlxjJ2Hxi5eHGlyTypp4ToPZOLxjYncZnGS4W4suXKlNlRsWbFjeMZw6WT/DTljjSGx8Y2JpXF8HHlMdkwtzB6flRnGTinKdySeYcyyvGM1hcfhLypynJmcM5YbE/IuDys4qWzxlo1KlZ4zjRw9k1Lg20rG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_98 : C (0x400005000080000004000400000000000,0x2000000000000000000010010402092410410401500000000000000) :=
  ck 15 "DRcaLY0U8TuGZTyjjPxmNZU4TjyVLY+FwbcmjY5yVMuOMflFloafJplymZjeNSw4umTw2R4sk55ZcY40sW5TMbk2JzxjWDe8jSLbDsqJz5JnJcbjMyjZZPGoxseNOcaWNypKxeWOT4xKNuxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_99 : C (0x400005000080000004000000000000000,0x2000000000000000000010010402092410410401500400000000000) :=
  ck 19 "BSjpZSwtuOR8lLoy4yYfG4Zw4/JOTJZw7DOeMZjymnkOykV4zyZVlOPLI5VH4y0pOZM7E3xjDjYzyVmNTOKypj5TJmVPGYZt40c8OajS2Mm+Jw8OyjkzG8OqUzTDcceTUpw6TNZS/IxziOnZVHGfGMxvkU8mM8k6ORxsbZROZzjUo8x8lZaGsqNuVLMeKxnjeD0w3GLjManSeLOS8moqzlGc8WG2KysrGZy4tFi84dMWU9yOToybK2Jcx5YxpcvGMVnZJXKeLf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_100 : C (0x5000080000004000000000000000,0x2000000000000000000010410402092410410401500000000000000) :=
  ck 20 "Bxw5TPMkxuSuLGPhxxOfFiyzjHLnGmONYZynDmbjSuRx5THK8qk05RxVlk9JlM42bK4zSccsm5MOU8qY8K5KuuVFjOVcajknWNcZYeWHN4zMpmcyxlqK1GWyblZwbLotyitlZXjVJLycrKlTKyrxZjcZmLZGtl5LMwznGONkdS2SbhxmxslpyfGmVi1bKh5UuMZxzk08YxmO5GdZLS8mM6pVHlUZlVeTSY8cXHxLR5OG2UsyZxocfhyo1jXYxsj2KnXGVkzlD2NG0OTWsrY1MVPibUrZFY41yZSbnJJ540rGZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_101 : C (0x405000000080004000000000000000,0x2000000000000000000000000002092490410401500000000000000) :=
  ck 16 "rMlLGeHlRzyMx44tMyuTJUlsrxPDo5YfjGTpM8iseOU8HouL8mY4luUsPRTkbbKjLHidnGfDkyrRmLJfDZj5Mlw7JKX40Y5xcOUxc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_102 : C (0x10005000000080004000000000000000,0x2000000000000000000000000402092490410401500000000000000) :=
  ck 16 "BLRpljUmOycrxJceTwl5QzfDiWXlTxOaFcjpRsxp+JsM3ixs8ZRxuVMqH4dIuXGnimTw2cqWHZMsb8NZWLgbot4HjD8LTk+HJi8mLH5VDT0ZZsf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_103 : C (0x85000000080004000000000000000,0x2000000000000000000000010402092490410401500000000000000) :=
  ck 17 "nFbI2wzi2M4yxylmM4y3jLLjHizSmJb8lYxk+JuUdho1w1GnZcLaI/KWlTOTKcrMbky4zJ+IXjOcZaMt0qNnFqTjG4ysm5fJY5mNG2GNxypnG5RcZxWcuRpU5zG5KPKTxpkvDYPLoynLJvI4mtaNB4/GY+Q9GZOTjxSzsmaLeULyYdw5WTLPB4zZjLjVlNk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_104 : C (0x5000000080004000000000000000,0x2000000000000000000000010482092490410401500000000000000) :=
  ck 17 "ZHw48Okblw5SrKcsris5SlxslnLisbRmR42xm5Sscyj8R2MXGLLuTKsPFjxeTMpk3IbOU8rC+MS7I8cyKssj440z8aM2U1NE1h+LJZ4i8O4rEfGJWcvGWWclGs44blM+TJk3DMvGkW2TZyS41bjGxLTKeYcfKHpsiOzK2NG2M0qdFc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_105 : C (0x5000000000004000000000000000,0x2000000000000000000000000002092490490401500000000000000) :=
  ck 19 "qnKqJtnKpllk5NGlxuUzKNZY+ScsnlRmyric1GZk8aWcafFYXHJnhx5TSOx4pzGMrY+NGMzkfSq8Zk44Zlyypl5Uqw8nGj5TKyuMyxU+JU5ZLxV0ZjTjXkZTw2WWxljOeFcQ3PFWoVtk8ZivwtHg9WNjRsXwlZzho7DxLOcLOjST3DNuMrGlGc5j5MdGM8cZI3lwxl5M8o42Muf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed1 : ClosedState 218 (red1, blue1) :=
(br 70 (br 120 s1_0 (br 122 s1_1 (br 138 (br 88 s1_2 (br 118 s1_3 s1_4)) (br 98 s1_5 (br 114 (br 94 s1_6 s1_7) (br 82 s1_8 (br 74 s1_9 (br 130 (br 42 s1_10 s1_11) s1_12)))))))) (br 76 (br 88 (br 122 s1_13 (br 50 s1_14 (br 138 s1_15 s1_16))) (br 94 (br 120 s1_17 (br 72 s1_18 (br 64 s1_19 (br 104 s1_20 (br 96 s1_21 (br 128 s1_22 s1_23)))))) (br 91 (br 128 s1_24 (br 64 s1_25 (br 104 s1_26 s1_27))) (br 118 s1_28 (br 100 s1_29 (br 121 s1_30 s1_31)))))) (br 88 (br 96 (br 74 s1_32 s1_33) (br 126 (br 82 s1_34 (br 130 s1_35 s1_36)) (br 116 (br 94 s1_37 (br 95 s1_38 s1_39)) (br 46 (br 74 s1_40 (br 72 s1_41 (br 71 s1_42 s1_43))) (br 136 (br 138 s1_44 (br 74 s1_45 (br 130 s1_46 (br 90 s1_47 s1_48)))) (br 146 (br 71 (br 42 s1_49 (br 140 s1_50 s1_51)) (br 81 s1_52 (br 91 s1_53 s1_54))) (br 26 (br 156 s1_55 (br 166 s1_56 s1_57)) s1_58))))))) (br 94 (br 72 (br 81 s1_59 s1_60) (br 120 (br 64 s1_61 s1_62) (br 64 (br 84 s1_63 (br 81 s1_64 s1_65)) (br 104 s1_66 (br 96 s1_67 (br 40 (br 68 s1_68 s1_69) (br 48 (br 136 s1_70 (br 128 s1_71 (br 152 s1_72 s1_73))) (br 32 s1_74 s1_75)))))))) (br 100 (br 82 s1_76 (br 80 (br 91 s1_77 s1_78) (br 74 s1_79 (br 72 s1_80 (br 78 s1_81 s1_82))))) (br 82 (br 118 s1_83 (br 124 (br 98 s1_84 (br 99 s1_85 s1_86)) (br 115 s1_87 (br 127 s1_88 (br 121 (br 98 s1_89 (br 93 s1_90 s1_91)) (br 136 s1_92 s1_93)))))) (br 91 (br 118 s1_94 (br 124 (br 80 s1_95 s1_96) (br 136 s1_97 (br 130 (br 46 s1_98 s1_99) s1_100)))) (br 79 (br 118 s1_101 (br 124 s1_102 (br 115 s1_103 s1_104))) s1_105))))))))

private theorem goal1 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed1 c hn
  · intro x hx hb
    have he := redFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


end P2
private theorem proof2 : OMA.W315P110Partition.H2 := by
  intro c e108 e110 e97 e103 e109 e217 hcase
  rcases hcase with case0 | case1
  · rcases case0 with ⟨x56, x58⟩
    exact OMA.W315FirstRed.P2.goal0 c e108 e110 e97 e103 e109 e217 x56 x58
  · rcases case1 with ⟨x56, x58, x60, x62⟩
    exact OMA.W315FirstRed.P2.goal1 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62

namespace P3
def red0 : Nat := 0x5000000000010000000000000000

private theorem redFacts0 : ∀ x : Fin 218, Bit red0 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 64 := by
  dsimp only [Bit]
  decide +kernel

def blue0 : Nat := 0x2000000000000000000000000002082000000005500000000000000

private theorem blueFacts0 : ∀ x : Fin 218, Bit blue0 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_0 : C (0x4005000000004010000000000000000,0x2000000000000000000000000002082000000005500000000000000) :=
  ck 17 "GNG8WpxmcTjZXKjbGOYbJPg9KvDi0eTDj4xrMcpZTLsWMtYqc8pmWTL8qGeTkPhjacVw9w6M40lOeUasZa4bDlcmacS/KWQ2PhzRZRvKU8ppjyh+UqcHwejkcq8jphmPI2fiod8o6icqY7kzKWM8odyTmMc8jjiybxOMWMvk0hucpnlK0s+TQy6yk45hzMmOcuU4xyZ5wnjGzk8YeVllMszf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_1 : C (0x5040000004010000000000000000,0x2000000000000000000000004002082000000005500000000000000) :=
  ck 18 "mZRsq5Jl0pJ8LK2LnInTuSscq8OOOlNmIbxxXkWcpo+HJK3jCzxidyg63GDm5Yx43yZZVDjGe5Sh5NKMvJVx8VktM+VUZieI2x8aTRp/I4zC5TiviyOScZ2UxryjhW4xrxllYb4sycNlk0Z0p4zclTk40bYWV04zjGPyWUdZVityVFuOeMqxfEnjLI2lY8ZicsZsryYx+MscU5TJyjTeeSv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_2 : C (0x5000400404010000000000000000,0x20000000000000000000000040020c2000000005500000000000000) :=
  ck 17 "BMPFjKuTRzLlSeUqPGxacnCzhzPFmTZPxY2Um0j5DZy8NRuNXDY6h1jJk3kzSmNjdJpMfKZWlY+UcnDLk8lmfKVjZSssaPKjZZcmR+UaxnJPKWXKWL4sVw2lPGllM4eM8ak4t4yWsrKosbI3kycNnyjZOVsjmOTMzf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_3 : C (0x5000000404010000000000000000,0x20000000000000000000000040020c2400000005500000000000000) :=
  ck 19 "DSxtMNjmXFR5jlYx43JZHDrPEcrmJPlUjbxjhxnisnypjU41MbYw5yXJ5DZOaPKppKdnyY4OcnFbibicpPGbIbkzGdjLTGZvjJxTnDOZg22MOsM54PHKVeGpcsm8TMeVG4xZx+VMjwl5M4dKeJyU88WpidKrMmNl4yxsyOVpuNGanHwnpSbJpzHnkxpjlcpWThbjKaVyx8pKbOLOTyMukzjY0seKTnI1uHTRnw1G45Yy0vhxqTYW3JOjY0fGYcuhq5FrFLh6/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_4 : C (0x5010000005010000000000000000,0x20000000000000000000000040020c2000400005500000000000000) :=
  ck 17 "XBnitMvKNi2LSsU6sl4dJnkVsyclmY3kbKXFmnyaVTjkY0bJnJ7kpMc8mlHhsd4yyqk8ZZXkzKcS2Gjnw6Vkx5M8qjONYc/GDuMxymeVMeGbQ8ZMzi0Z+Uaf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_5 : C (0x5000000005010000000000000000,0x20000000000000000000000040020d2000400005500000000000000) :=
  ck 16 "EsyrJoeUfGaZcY01kyY9iPXDnMMOO5Ko5PiyZUtw5fI42RyzLKOXkyZxZ5UNjXK5HKci8OlmVM+RyHxrKlmHcY8Lky5LykuOM4Y8mPQ5vGmK4rZjPlQ8bGkY3HGbwZuNJ2MzZVcHkXnyZRysnGelixlTyYzxGymXjZSxtw5ocsvipyYsuPDnDws2NkqxnlUplLpxmR/FYx5Up5xpVLkyaNyqLmeLFsb4qyZ0ZRrLymOHSo3ijceyTmUxsZsp5LJccPJXk0nK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_6 : C (0x1000005010000004010000000000000000,0x20000000000000000000000040020c2000401005500000000000000) :=
  ck 19 "BQeMzyHHLlWVXKXJTlOM4y8ZZHGxrg5ZcZWK5c8irHiWY3HyppMZPHkbFcqofhy5BZ2HRldzDmTRpcrmI75EaeNHwsca5nxoatKrkXYXUN4zSpK0/Fo2UtKN5Uw8snkjPFkjPxZ4nGqO3KKukxnRl8ZlJspnGaOPjRzKN4bRq4cRecZk5xVjeMZw3KuTItypOw8ojdxnC2ZN4nDljWStM8UuTLxf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_7 : C (0x1000005000000004010000000000000000,0x20000000000000000000000040020d2000401005500000000000000) :=
  ck 19 "ByLivGbDplDcqXkylcjO8J4zEab0OjOUsnjH4ysmxbUyYuVYfG4kzw2cyqOcOlfFaLMk2S+GpTjRvIufGYeHHktOMpxeUzGmXE3kPKmJnPw0uR5MHZOcnKY5sWmkyNxk8fjLFysVlF2UtGXic8mSupbJHL4pVnGZwc5VTQ/FWLmYq0eLGyuMqfFJZ6VF4ymW4pypPyVI9lMm41Jx+SZmyxasxcZeHLSM5yxmcqZkY9lTlM0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_8 : C (0x5000000004010010000000000000,0x20000000000000000000010040020c2000401005500000000000000) :=
  ck 22 "CitZLnIpucpsjo5spqMVuSeSc5Ryzhspk8a8pGyZPkbDPhw8bgtqWM9MXjRysuMnMplllcaMzljMxni8qxo3lIx2TxlMbcop5w2lcaLjSuVXhtGlNZJ3B2VlymVi5XI/GYnk0VuMtljRsqsuMpPg8qOWM4y+GS2TZjjUqV5OPC0+Rw5ZynFk3JY0svxjZk1k0nHilzkw5cbOFynGleM0xHmxrMa5RZXGY8puR0acZ4WNyyOcpaNTw08aRx2HwdpuKZyZbKjcOWLcjpjYfDorOM140bKpsOjxlxpLYsq8NmyR7KlHjg8/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_9 : C (0x40000000000005000000004010000000100000000,0x20000000000000000000010040020c2000401005510000000000000) :=
  ck 20 "ScmcZcOY5UrsWOzI2HkuHkccfKaLDlycM41o5cjng3LjGcbF5KcpuGuTUZ8qRrOjjHmVRpNY0zxOiznKspOyhznlSw8ovFWWblSmcjbM8mGdYanB48pXkTJnseSs4msWsv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_10 : C (0x10000000000000005000000004010000000100000000,0x20000000000000400000010040020c2000401005510000000000000) :=
  ck 19 "w8mco8aZLZR4zjclMcs5M7KsYrYeWWSxsp8pmVG4c5OUWclnGjeSTcozynGacmw7g8sZZxuVIdnGw3OMWXQrw5bxjDNsWOca5UluMbSynJnlUxsmLK2U84lw8cOw6ymWYzMpuJ8mbLkzKyj41NI/GmUsuWHDwa5cbjFslyo55JxxsjM5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_11 : C (0x5000000004010000000100000000,0x20000000000100400000010040020c2000401005510000000000000) :=
  ck 19 "DMccZlLMWWcZlkvFmky3is0mK3KNhd5HLkpxbI7k0pw3D2TKvKSnqZJzGZ4nKxbUdkspsmfDpkyuOVinFG8leSpNlybI8w7g7UrLFbyWS4WsuS5KMbsyObh2RssxnHDkzjONQ7HFm5XlMmcpxZyypYceTZMy8aNhuKx2RzxWOZTpLLjJ4zOVyljOTLNw5LMuWVKsseR3jKOTUvGM2R6XGWknYzY03KU05MqbKynlMT8WmM2MPSbg8XR8lljlyTqTLLGXC7Fj4w2eTHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_12 : C (0x205000000004010000040000000000,0x20000000000000000000010040020c2000401005510000100000000) :=
  ck 17 "U0WylZXGHOHMWeTKbkzRZyjbFnyky5KPOUW43KMeF1lZwlOU5S+LkzirM4cZyyZvFixuONTKM/GaUsuVGbKyuSNmw+Mw5jk48NpxnDbJNZnkZpxx8WmUrLkXKPGPiox5cscSccXhueVUmR3FcsWjPjJZXMo5Ky7IeR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_13 : C (0x5000000024010000040000000000,0x20000000000000000000010042020c2000401005510000100000000) :=
  ck 17 "Exqk043GHyOZNxpVZTLGsZxTL5McpacnxpLZG5UzLicbHGZ4zSzwdZOLSaPkxnjSqbypTmhdE8mblUcZcqk5ninNkTZxmcm2UpzSjLo3I5VlXJ8DyeUrOM4yVbwxibeLUTmTxll5M0aUrTxbiZcaf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_14 : C (0x5800000004010000040000000000,0x20000000000000000000010042020c2000421005510000100000000) :=
  ck 22 "M0dGzEy2UrpUrlNUlVzhcuFxrOUsrGaUrkzzymUsZuSy5M5KyccWxsZZZymU5xuVZHHwtpZcOkZ6Ry2Tw5LsaaZlZUO8qMxxpcxrkzSVuJo8xmXEzuDjXFbGyK5G2H4sjmyVnJnxWKcp41kj0m5TGaNzimPB8xOZOK2PDnFkrZypmOTh4yPNk55MzMqjY2LTyWOcpM8ZpOS0eTYbRsZ8Zsm5FzG402RbLGpi2XJqNlnD5HLGR6cakzpv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_15 : C (0x5000000004010000040000000000,0x20000000000000000000010042028c2000421005510000100000000) :=
  ck 19 "iaeVXSk4dbJlU5OVxjGnHJmbjUpyqXHMVpeMqxlYX4rMc4HYazyWObGOllMuLSrmNlXGYnMXyaYy4x2Yz4zC2OcaTyOZk2ZK5Y03jI5NjTLXErlk8ZjXGYzXkHyZTnKUeVNxU05Y5Sy4ccWfGlk5NLGWjPJW8o2TlMmy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_16 : C (0x40000000000005000000004010000000000400000,0x20000000000000000000010040020c2000401005510040100000000) :=
  ck 19 "TQ8cZpZmcmMeU5izTxYdONZSzjM8mHK4ZbMq4ZyXZMnkccWxlxjlxaSx48jOM5OS+MpspcbEbZlXJMqp4p2UW2Tyk4NnZlfGjUpxuS45Ky5Mw7HCZ8MucM2i8jl4lysbHKpli2LGcrhtZLkncZZR1h3GMxnk1kyLc4yNybH8qmKc2SyZ5UcqNW4yZx5RrRszJZNw1mZxqS5Sy2LHk4/KmTZLYcx5SZxhtzkxnFxpZnGZ4kL/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_17 : C (0x5000000004010000000000400000,0x20000000000000400000010040020c2000401005510040100000000) :=
  ck 19 "ByxZxqKcmyfKHZTkqfGGzZSzyY1kdOORsdGZyZRzhvjLMXGZysWXDw5Y5jM5JuONxpjjJ4nZizM+TMZTlw44zPKZOLS5HyZi+SycZplycaVOTZxR4zsZ8aWNkzlksTyZpnLKLWOVM4yfKpOOeMsci8qcmco5cpY5FtjLnkrMkbw44ynGzk0nxotknGflLKG8bJUuK3xZjRsrGS2V5Ma4yqLh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_18 : C (0x5000000024010000000000000000,0x20000000000000000000010040020c2000401005510040100400000) :=
  ck 14 "BMpofJYzk42TypRyvFljSnkss5LPKYrZZJzMj5Mk454XlMPxn"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_19 : C (0x5000000004010000000000000000,0x20000000000000000000010040020c2000421005510040100400000) :=
  ck 19 "HHHKmcmjyNjZk5MZPHho48ZnGNlY8eHDxqmk3J4oew3I2ZXKjp40cpsOS5fJZYzZLLHkbORsrI7I2NxmwVtlGyl8kyy5NlkzyZY3lJsVcaXKTmZLOVONnDZNlh3FZmSuK2M0Zcjys5TKxsbyZWNMxyyY3Hlk3Jlmiyw54jbI3OVM5Flsd5GlTk8ajTxi5Y8ZnGWHj8o2VozMXkysXKN5TkuMcpxlZjHjcaM3CuZPMinZ4ZyZlxNpymcjOS4tJnky5ylZlwsuRT5RdxkZ2MrHljWTPkcXJWOlUcZ5KyvGkfI2YzKc8HlLG4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_20 : C (0x5000000410010004000000000000,0x2000000000000000000000000002082000004005500000000000000) :=
  ck 17 "0TMy8WTPDZWcpXFofKsYrOUVzixjT8k2OUpodlH4xplL5UmZ4yqnJjyPyaWOOMjOWUa4+NFl3FOTjRzDWXJjlcZNk+SwrycpmM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_21 : C (0x5000000011010004000000000000,0x2000000000000000000000000002082000404005500000000000000) :=
  ck 17 "DJkeSG3LskXSl4tM8o0eUrMqN8pLYlcOUZ5WNw6Y1PhbSakrxZjSvkzRmTyk5YxvKqT8WTZi4eUljZZ5E8qbJT8MaxuHKcbkdG2SypwtFZ6Vyqi0+SK3JYx3JOVv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_22 : C (0x5000000030010004000000000000,0x2000000000000000000000000002082000405005500000000000000) :=
  ck 18 "BKVwuidlLDTi14ysclZyZlOZyl8RtLKmWy5JyxWnhx5KcZK+WVSWsqcnyR4dYxph3DypNZeFcyTXyY5Mi45Piw7DmyqOU5U8h2WVMb4zHJWk8k5qWVMbsY2WVjOXhf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_23 : C (0x5000000010010004000000000000,0x2000000000000000000000000002082000425005500000000000000) :=
  ck 20 "BKXSZOK2U4zPJTmZHiszxxZU4zZU8ji0T4xxqT4rGeMcZNH8pY4sjeUHxlkbOVyeGyzGmTK3CzmPhsrJxXM4nUrhsxnI45CZ1zlSvKVylOUTbkfKTL5VGjcHitlLyUpbisT7IyuJj4bxjhy5M4zxjpGmVzjG/JTMeWJsw+MrMOPlNOHMnhobeSlxcmcjhzK0leNnGMbWFxtkrZcLqHZRysa5LMvjDPJORdxkZ0x5nlBuyY8Vk8VllHOMcZeTTxmUzh3EsPcpTpVMqM4vlMmclmL4cuLU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_24 : C (0x5000000410010000004000000000,0x2000000000000000000000000002082000004005504000000000000) :=
  ck 16 "BDyPHDOZVGs4so3ci1kcs5LPJlZXGZSo3FZbFke5TFxlpUuMbcfJZjM4sxVsVuNKck7GGy42U8TjZ4LRrxvDonD41aUj5TRaNxyN4dFspjPE8i43lNSWY6PI2UzlXDjyaG3ymU2StSp2OSVy2MqsM6sM5YdnDqOl40OVmcaYrMzjlK8eM0Uc8mjsNOWTjw7GmHcmNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_25 : C (0x5004000010010000004000000000,0x2000000000000000000000000002082000404005504000000000000) :=
  ck 16 "yyLsVmxqRzyONkbF8ZYo7jGeUmeSsLWcjOXIP8VZjOZNlMqU8lqM8miW3krRlJuj4zMcpcOmSzZVxOSz8HQfizMpjVyZSfGozR7JYq54aydxUbKOcpjWVOVeMuF0ZGc5xpjnkmypU+SxZYnv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_26 : C (0x5000000010010000004000000000,0x2000000000000000000000000002086000404005504000000000000) :=
  ck 19 "ENxkcXlMfCzLOVNLcYxT4klvFS2eMcxnPIcK3jhzDTsXks0mVxozY8WGrxaNFM8w2ynlNPlJ8UbpGlPKTOiy+VKo1Ky8Zis3GcamyLj8OYPGNsWU5mNxqWMbOMVnZVTcTUuRuHPFlLkpcsY3ng8MXsZjyNhmeNlMxn8pqUXC6K2LXjSmNNG5M1kycfjUsZw2NMlz4srKYzlcB+slknbi0ZjYx5OYszG8WScecSc2TLHkd4pNlJc8qLhw/GNlZY2HSl/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_27 : C (0x5000000110010000000000000000,0x2000000000000000000000000002082000004005504004000000000) :=
  ck 17 "Gh80o2cHcqMeMN8aacNKziXHjTUOXFxpeGxo8U3GVRuUsO5L4xXKZTL8WNLGpT5HDxI858Tpg2FzxnOGmyaD8pXGaMeXDFvgnnGbDOPyMxZccOZ5SyOPlDnIblk8mjw6akZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_28 : C (0x5000000410010000000004000000,0x2000000000000000000000000002082000104005504004000000000) :=
  ck 16 "0axwTtiznKllZcHYPlUq5NGyXGeLHLkNtxWYdizKXlHJjyqlSleVZU0+Q8yFc3lMmcMbmPyYZzDya4chtk8HnHwuljJyeUrJo5xleRVnFjkfJHxLkL/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_29 : C (0x5000000010010000000004000000,0x2000000000000000000000000002082000504005504004000000000) :=
  ck 20 "xWGPLjSyWywu5NMmJcyfFOVUjZ3KpXiNnMYczyYydh0q3Jllosr4dDS2XFrJxaVDqzjK4WbPDHkz8o2VizOMrGdGyVNk3kLYWjy8keRcPGuTHjM8lnymC84WcOWjcOONMan5ScqZcYXuKczlFSxY3sifEnOKcxVPjPhZdCeWcZkfxWNKrFmTaVVKuF40sjcb4qxic5xkOl4x5XKlYy+SnGUmvC6M4t5MmrB9LFY08WNxLjFg7cqnGXnFSlpXjTGaZit4sz8aWE85NKTycmXlGjx4srMxM5lizKeSzxY4zPkxssmlmLORnkdypYnY1LGpvCnqFzGfhlxsxlLxf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_30 : C (0x5000000010010000000500000000,0x2000000000000000000000000002082000104005504004004000000) :=
  ck 22 "MpWQ2KrZ8pTiw9KzJNLjuSsyx8Ua5WI248jStJi3jlJx5HZGl8qYym4sV5ypjK5YiluxvFpDWG8GPi8YR9xqPyODcNcofjUrKsfGmkXjK5LicxqleQ8yjxl8NK4cLuUdMlWZS8ix4znA8zjeNGxyTmJzsZmyix/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_31 : C (0x5000000010010000000100000000,0x2000000000000000000000000002082000104005504004404000000) :=
  ck 16 "Cpw2cmOcmjaYpdG4w7i0mcuXKUbM5HJzGTNk/Dkllnhh8ZuHFxfJG44NuML4dMWVJY3cNjW4qWNzI45OSo+LZU8iXIzo35Mak0Zw/KRnLZUrlMzxpYdkyVnL8jTqUleR0mXlRlw1WKVyWcrxmOHizY+THMmiyfGOlk4ccyWWl8HYeQ3g8l8o5Q8cNj+MyNxZyhzPFmOTNyVY5HidcmoZ4s5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_32 : C (0x5000000010010000000000000000,0x2000000000000000000000000002082000104005504004104000000) :=
  ck 17 "dSMzF4zcTlGfFMsH8OZR2MrDMfxpOWLI8VxOMP4sXKWZXLJmeHSNyjxpZRTcfFkdjRlyl5FcYueTGylWZ8i5NKcpG+DZHlPDMk8+D0sjodOw4xv8ZllOMzFZyo5HpMtFWXxqaQ7GeTeVDko3inI8MvjMT8OktOFuMwznFeKG3MvjQew2RvGXFixnka5E2N5DtxRj2FzZSm+TTRZsWOFyrlLJxvFmo0ccaNnKa8kZ8hxseOSY3LDaflScobE/ItTJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_33 : C (0x405000000040010000000000000000,0x2000000000000000000000000002082000014005500000000000000) :=
  ck 24 "DHKxmY1lHDuMjo+SKl5LD8Y5Y1C2hbM7LnQPka/GHLY5WLUlcZ8MeLUlPJjsG08OTM+R0ozD8pi5xqeGOxpjGc/E2UjsPKZOUbR8SscenI+RzJpYax5HyWxOhx4cOZw5fFLGcmp55Scyo2NlUZ8NJ5ZyOofhLmyp8KWyriyPKmyw7hWV4ytOLHJj0ktk2yuHTGPDscaTxLuDwzjlci/DZYOceTQ6sM7hsh2UrJ5PjNJsjyizJyqM58pmTFsuL4jFe3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_34 : C (0x5010000040050000000000000000,0x2000000000000000000000000402082000014005500000000000000) :=
  ck 14 "FUNyycocXjRsLY5vKY4dKuLKwd4vErFOh6eDPJylk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_35 : C (0x5010000040010000000000000000,0x2000000000000000000000000402082000014045500000000000000) :=
  ck 19 "RpZM5XGNxklx4cuPKWMclyuSnMp5BvijrKmcTOWNjOUqZlHL8F5bKkWP8otjGW4tGcVmVyTZ5Q4djxSzuRmnGnksllY3Ji0fGY8jOOU+KcM2M8lcpU2Xw4uJs4lsyizLwco2/GONRO2IvJxnjE404+JZylcxZlpR4s8NeUyYth9G4oou2xmVmNw1Krj5RsnI05TPxlMeTLRjlweZcZeM0aspJuPjTJMsnsTjsqV4yLyMvKTlNhtZUl4PSl8asmY3JkZrkT5SvhymlJ5ZclPJ5HJaHcmcY6D140clGvSoeMvGVYy5yjWk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_36 : C (0x5000010040010000000000000000,0x2000000000000000000000000402092000014005500000000000000) :=
  ck 19 "Emk3DHjnFlNxh2cpOaNR40tjR5Th0sZsjnGuNUpUfC58UqeLOYxqONI+VcqUY8uJznEuLOeDM45RjucWHK5Rc5cqmTmKzaT5VHGxR8OHOMyrhvJsg4a+MzFcpcrnCtiefDlYYucY4Ntk+DxsWNxlLOcY4cuKzyGs2LZxjeLNKbJWcOaWXKZVll4xyaNZxYdsahtlRrKl8pHPGOYbO8lkzMHKcbkdic+TFxFn4yco6MzmLzh0mOWNxXxhs5MxmPiRtsVDdZTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_37 : C (0x85000000040010000000000000000,0x2000000000000000000000000402092010014005500000000000000) :=
  ck 20 "UpOG5U4zGcuTTSrk2XEydLOVTitKbMsqZ8pjjMysnJnjOHGlmNlyWZN4bLHlKxlbPKGj5wzWK1KZyj8oyuNJyyTGvyNk2MmnkcOMfllUx4szGmdlJo40rymfFoxwy6L4yG1hyy8yY5OE/B4tj5UVySrjcOLWScyx48TyHWVlLeJjhy7Jh43KYcrFsuJ0xlsaPPw0rKlPZMsk7FrlGN0acbjFyjymMeONLS5TyHhmXOVGsrOR8aaHS/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_38 : C (0x2005000080040010000000000000000,0x2000000000000000000000000482092010014005500000000000000) :=
  ck 18 "S0nIraw0uWPGODnw2nGI9FrllTGxnGy8OMp4pccriPOLTxWZMyeM5M5UccR5k+VHypmYzSsspXJZZ5HLHGnFJ5Ry4bM8Oj4w6Z5HHFpzFs8ZjZJdY0s4syLtODnGhp8Ymcq4+SxtGsR65LMaYyPDx5VTPFOkx6cY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_39 : C (0x10005000080040010000000000000000,0x2000000000000000000000002482092010014005500000000000000) :=
  ck 15 "xsZkck5uNLjLjR8aHMbnDmHZTkseU0tJypot8D0crHg3FuI/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_40 : C (0x10000005000080040010000000000000000,0x2000000000000000000000012482092010014005500000000000000) :=
  ck 15 "NDyM41lymTckm5RxnjMzjyZmSzkcqwto3knxLqUsmlcbGoz8YZ5NosZyTjT4U5xi+QzzyWWVGzjLGXK4qtQueSv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_41 : C (0x5000080040010000000000000000,0x2000000000000000000010012482092010014005500000000000000) :=
  ck 22 "EmyXFHZM2MuUVnDynnFU5lYzK2RaY5TycmTmeMy4rNKS41k1ccZZZR58pHk1jKxmeVQ7GPjRuSrwy42Upw5xprJlWYy+MazGY3Fh8U2sqlZbKm4wtZOY8sppH8aK44bKcmZ40bGGy5xjOYzONy5UORy5M48XGkqTk0eczGaM5ejLyOaeUWsZycjMrjyaTJi+Yq3E5o8Nljiy0X5KLxplymmOOWTTHil1wzmM4cjlz4qiZPMXwyuZksyeR48WljFvjGK4djPGHOZwzDnsNLonv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_42 : C (0x5000000440010000000000000000,0x2000000000000000000000000482092090014005500000000000000) :=
  ck 17 "UxsxZxk48icm5w4fGaVSsyZPGG3krC48mM4ytKXZib5RNvDmZZLM5Ro8pOXFk+UxsZizo5Mp8lY1cjmPxMqdjRsPlU3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_43 : C (0x5000000040010000000000000000,0x2000000000000000000000000482092090414005500000000000000) :=
  ck 20 "BsnKpZNcZZjKzjNZTLZcZY5NOLZLHJuU8YsdDmcHY3hx0syXjSjjtwltGeTMp4zGNyPKljOHOM5MxuMcljLPyaUuRW4azZJs8jNhtmT5UXJPGyF2Dx+MZNjPIx6HcxqVkXTxknNhssuMVs8OjMeLKjxp4px5SpymfKLnlLGxmYh8XGeLPCy4eOLciZ42fC4LdhzQuw7kxjZxY5jkndkdMjHmdkaw2pfFpHHkZxnKnOMNOxY8dkxmzJshs4eDPyVk5TZLHbKmLkzXGkZ65JxaONxWMZ8LZaRnHJpLjnsVLYzLcqTjOVZMpysaqfksyyKyuypybKWLJnf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_44 : C (0x5000040100010000000000000000,0x2000000000000000000000000002082000054005500000000000000) :=
  ck 18 "jPFslUj8Kp2StYzNDxWzMllTllTcY68gvhzNLFbixnKsWUvIzixeNNymTcZQ+ZeHRjh/DalWJsl4dKxpymj5RjoPHwzjcWWco1pYdkzJuHh0OOU3FfkTjyVOLySZzjN4Y1nBrMzk8ZUyuGs5Hw4zkl3yqGmxsWmuFrJsRrNmMfGZTaTnjJyxsFfiYtxyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_45 : C (0x5000100100010040000000000000,0x2000000000000000000000000002082040054005500000000000000) :=
  ck 14 "ZzI7JJ5M8NjHjVhbKcrlLNwxyWPlDPjSq3Jka2RcWvB442Jxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_46 : C (0x5040000100010040000000000000,0x2000000000000000000000000002082140054005500000000000000) :=
  ck 15 "Fph8jG3GRxxsOy8hyaOeQH8p8ZpWOLibF4sxsuNMJ4nk5xY3lMslco7KO4w8rDOXGyixqxb8aY2VSOxOjG+VSmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_47 : C (0x5000000100010040000000000000,0x20000000000000000000000000020c2140054005500000000000000) :=
  ck 19 "DTJspjOkx3DqnGLlyjlDcaNsp4mnLxmMuTGNuZNGnJzDjcqxqM2NOHXhbHKxw5DZ8rlGzJpjh3lFTy8oXNjTjRxZp4c0ymXDeMOmPjGcpxo1hH3KZZTYcpvD5MWYfKnY1DmLZPJjpNLwfJjKvxi2JZyjPZTQ7kypcpWFs4exZlNaM+UWXJsWyoV4c5HS8Um4rKlclzDPjeLQuylPGjHyUzlk0spzuDivFaMU/EtOS/GMh+DlhzlSp0Z9DZjZR3GS14yi8B9Hi4dD/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_48 : C (0x5010000100050000000000000000,0x2000000000000000000000000002082040054005540000000000000) :=
  ck 15 "Nyqw1mKw48o+LRuRxyk7kxzHyVTK5TkS8uSblQczyphvyMlkeLeUw7DPGL5RrHKZfGWMw8mllyjZnizMOxbDodknZeDjyclhzGvlKyywexnP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_49 : C (0x5000080100050000000000000000,0x2000000000000000000000000002092040054005540000000000000) :=
  ck 23 "bJTo4yfGOTVlKotmTWGyfJcZ4xbHZVGxbkpXYsZUzxi3MWeTRsjyOlynKi42HdyD6GcnkmZyNjLw24XMaccZWZjR4yeV8R5HHB5jNxa4vJllHiXJnkyVThnG8mU7jGozlK8qxeMcp4zJdMZ8OmLSmWmccmS+TQ8aU+UzKyPpFZHnGdlS0bHP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_50 : C (0x5000000100050000000000000000,0x20000000000000000000000000020920c0054005540000000000000) :=
  ck 18 "CZnHKhtSnB7jMxM7FlxjjRvlJmHHGqzlGLxjGfE/KcW8TjHFWVyxlLx5HJuY1B9GmKcrHyalYy2SzZS8i4tjMpxl5MnyaVOTLLjXjMZ0NbKOk5XDj8M5MbkcXI8qeGcLw8S5M+FzKXI41PIZecmZWNjMycbJfissmcaZmS0sq4yzlU8krlSyys5mclot4aVGbw5lG8UuHkVnf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_51 : C (0x5004000100010000000000000000,0x2000000000000000000000000002082040054045540000000000000) :=
  ck 20 "GJ8Zi4puXKMObPKWReOSZk3KxT5LI3FpNyR5PFLVmTOTXF8qMY2cPjJmTlhtHjykcyVcLfjUWccscobT5GNyWVGy8KnmGbLFk/hzGlZcxlUZ41PJM40xlW4441U4yceSdwcx5OMfJLk02FY2xp4zGcn8jMPlJZl4qyseUxsqcuUlyJbzGYzyYr5MTk8yjWV5SscaNh3KjxjM5TMY8Oj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_52 : C (0x5000000500010000000000000000,0x2000000000000000000000000002086040054045540000000000000) :=
  ck 20 "DTLGyNktyNyY2VwuYzky2Sj4xxyq8mHFS/KMzh0lm8OYOjyONPGT5MtQzNim5ZPixzIzkaXFpvDorPxMchuUq8WZXhyxsYsdhw2l8M+UjOG8VHxh2R0nGPJ5ZFPFlcr4OGb0U5yUnipcYt4eKceNMbKN/A8w2NYysz4OwzjxVmUWnw2HJpPH5TMZnFxpo44zDqpclOnnDYnHLkRvxajOUxw3i5TMfhxc0WlMpx8Ycq4tFng8cxjuMVZyyo7jMxmNy/CcOXGTci40+I8jlPFOTN4aizlGcm4nG8MzljDyw8/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_53 : C (0x5000000100410000000000000000,0x2000000000000000000000000002086040454045540000000000000) :=
  ck 19 "DEbjHLyXJwK+WxpjkcbHksZ4xrQq8U58WmNiwx4s8o5XJlTifC2LM4zIzPkc4ascWn5HGcWk3JjsY5xLG6ixvKjk+SmVpPJslyWcini8ZNOyOUeG0cuUmXjDbPGWlLqFcmnIW45+RwzxppPLw2UnFuMNtDo8TnRZlo41U5eNRZxmR8kzyqNxo+UoxuyOpMpsvjNKHWNw3GY8aaHTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_54 : C (0x5000000100010000000000000000,0x2000000000000000000000000002086040454445540000000000000) :=
  ck 16 "FSWdDymS6RL4sZnDjpyWOXxR4WXG4OPyLTGpsacPjSSuY3JmsjuI8dLKlJt8F5jMcoy2PFWeRY8osvGkeOV8Y0eKbGbjSxsKnw0eHHjGzyOk5TyHmRnFfhtKbJmU+KHxOZw2f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_55 : C (0x5000040080010000100000000000,0x2000000000000000000000000002082000154005500000000000000) :=
  ck 19 "BLSssTcaTlyTcMrlGNzGyK/FkytlMj2THjMmT8lMsxnKOT5SqmyWyj5SWxlxm5KcnJllXKalYynYzT41GlcqVw42NPGTh5yYblXyljMceMbORscrlGyOY7HxmlZMbjNF0V4a3GlpMsH5LGPHjjRyY3JqXP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_56 : C (0x5000040080010000000004000000,0x2000000000000000000000000002082000154005500100000000000) :=
  ck 16 "BNGZlFtnKOYzjMsbjCvxplkqczJZuTLjRxco8aXyViZOTzjMh8L4nJXypLMOWXI7HhmxrkHbJcqfJZJw+KL0eLJcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_57 : C (0x5000040080010000000000000000,0x2000000000000000000000000002082000154005500100004000000) :=
  ck 17 "COcmcqYbPC0uYZ8MbGeKseSOybG8OkY8eMeUXSscY+FbRlmcmWRvFkuNKP8Yw+TLkTOUn5JxjY8jcnhjXFZOXJU4uTPlLGaxlY+LQ5xaOyZeMbGU5lYzh0p8aY0vDodh1ZOUpvgvGWTcR2R2M8YzNiV4abG4tKmyx/E5OThnJ2SPIbZWSN4xnziyF43C5Yx405NxNlTwblZMdkbGeUrYc3kjPFjkZxZY/DozODld5GK8i1yyjh08mTZG8WWMspeNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_58 : C (0x5000040400050000000000000000,0x20000000000000000000000000020820001d4005500000000000000) :=
  ck 14 "VUYdyjLo8OHRlh/IeE8kfw2HHOTJtKsWcOYqdl8k0l4c0eLG8ZVY6X"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_59 : C (0x10000005000040400010000000000000000,0x20000000000000000000000000020820001d4045500000000000000) :=
  ck 19 "bUVXGjjYyfGWD48acmHlk4tSZzGuHWcMPizlylSU+G5KsmjybGlVORs4zwzkPYbMvDmMtyplTmF3inGWmVmxmbGI8q40zHkfjR8o5U4y4ZPKPC3iVxclk2Vw5p5TQuKzjOLSpnG4zK40+SJ45HcS6F48cMuOM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_60 : C (0x5000040400010000000000000000,0x20000000000000000000100000020820001d4045500000000000000) :=
  ck 18 "aTxlbGnIeNhexHK4ryllMeXGmM4nQ24jZPLibRpcWlY1xZmcqM4NeT4qcpyKnaXJmTS5Upjypl2TG/KUMd5KeRppVuQ7SW4qsyM7lJssWlTMo1xXk5LLyVmYceMPTG4j3isPE3LKpjRZ3JOVpG0dylpFXN8NFZjJ1ZxYL+KLY8qbItlw5lUyXkW2G40yPkZ5TNK+DZaL40dJOMuM4ssY/DpOONSL3GZlZi0uGPZSsZZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_61 : C (0x5000050000010000000000000000,0x20000000000000000000000000020820005d4005500000000000000) :=
  ck 17 "MZnDlcWNxOSPGnLjMrjYtGbHjJNnJjnJuMVlw2Nwx5Sl8XxHieNkO4yzDjkfkc0sp8U6NYy40XjThsZo/DLiPYZWcpjOKXJPJmcryWOHKslviUbjPGUc40bSXl5UrMlmHyaMY8eMzcZHkNnjixoz8Uqziy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_62 : C (0x5000440000010000000000000000,0x20000000000000000000000000020820105d4005500000000000000) :=
  ck 15 "DGJbsllUzk4tRWY8aNGz8Y5MsqlS7hsvKNSMss4+LI5NlPE5o+LRzGh5wZ5ZVhtlI7zweF5RsaySnYcflDyVkbRxnymcM2VjlRn5DbKTYzyoc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_63 : C (0x50000c0000010000000000000000,0x20000000000000000000000000020824105d4005500000000000000) :=
  ck 18 "BYdxmVNjyrGibYPMxjeJcacONHjORfjMw63GWWLB85FuMpU3ks5RysNlR4zOVcZj5KXFZaGz4jcplnGTjHPJjJbLPxoZymy4nHFqzlUswy2xq8Jj5Umw65I1cwXjxYb4ZbMcqTlR6VyYyzg7TGvGSvhnFyhzOTlPCrLji4/KM6ZHMONh8HOVyWa4zMU2PKToxWx8ZSn4Tpxlk4bf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_64 : C (0x5000040002010000000000000000,0x20000000000000000000000000020824905d4005500000000000000) :=
  ck 18 "ScTrKrE6OY0aOZxmWNxxjmMy+LLHDbC54zK8ZZKx4pso2c8WTZmMqypHycjTjw2bGMp4c8am5LRlxWPGZ4sso2T4m0yaclZnJWhzxmYzM42V8aHLZVijjTOVw2PFW4lmPGcPkcZmxlY8o/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_65 : C (0x5000040000010000000000000000,0x20000000000000000000000000020824905d6005500000000000000) :=
  ck 18 "DEznDY3IcO5OR5StGHF8lmmVcmkfkynxjY1J44rnJjOHOWGxeTJsaNOlU8TobeLMqZk3FZ5SsVjuJxrSaPJRfyqK2NTimxsyaxkxbivhbKZxhznhnKaXONGxsbDOpOS5xpY45Ja8Oozjk5SzJcrknDmcfjVEtHk4sxXjTymNymB22TFbkw/kTxySeWw2ZZLOXkh5S5GxuTHxoef"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_66 : C (0x405000400400010000000000000000,0x2000000000000000000000000002082040154005500000000000000) :=
  ck 17 "SypWXJaK5Ul4yxnDHyOL8NkcY3g7M8OZYbHjRuVLkdLJlcWoecTo1luUqSvFyLPGOTjU8TllZTXFmOjTjOXwyWcPiPicXGV5KrMaWcZzFnymNZSsyqVk3OM0lsaZT4XHJzHkTnJcLjfJjYxeLlG40x40amf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_67 : C (0x405000000400010000000000000000,0x2000000000000000000000000002082440154005500000000000000) :=
  ck 20 "EYzkZfJY3DheWMXJaeVUeSPSyZPB4/GWjSrY1g8XHKkncYTPnjLGg2cvE5smVjYfIuKXjlFfyRuR1Q5VlWccco2ZVl4yZHw2GjtPJTPypHG2lBsPZWHcK44dxZcUeRd5UOmZVwuVY1kyrykaeY8l5UpY8idhdkp5ybDaGzLi+MxqlxTORnPGmVLlMZ7IzjpeRVspxk3DsoeNjNk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_68 : C (0x405000000000050000000000000000,0x2000000000000000000000000002082040554005500000000000000) :=
  ck 17 "KHka8qOM4xsuTGxTsZJuTlN5TI2XGoz8jjWRXYdkWZTTyqjM8o7i0jZ4zJY2LbyVZJZ5GYc54aN4jxjsWMw5/DocPJmmPi04cjsbGyS43DWKw2eR2S+KaycanB4zcoceTHj8Q+jKTnMk7GNiznhsxmHLieM8ZpW5MZuKycmcYrTw7GjkdlyS5plkeQ58VZGuUc+NHE2izyOH4lcZlOyYzORssuK4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_69 : C (0x405000000000010004000000000000,0x2000000000000000000000000002082040554045500000000000000) :=
  ck 21 "GxnDqG0eRdI58DtcaUyyY40q5K8h4tlcjmLyTnB2TNlLRvkxakyeM2UfKmY8LZYY5fxS5NlGsnJ5SbKitOXixqq41SyVjZSuRa8WONOLicZ54bUcObMmlwuNxrGWxjNxJuZOHDnjM0aXOM0Z3lFlFa40s8lWOS1S8NWHcSc0quFXOGx/DaNNMZZjuHJnGc0Y2PisY3ipbQ540bQrjwx2RseWQ8t4csjTlzA6cpnHk05MfwPh1LitkcM+RcbFlLPJRsnjY+RJ8Y46KVxl8M0O5Dk25f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_70 : C (0x405000000000410000000000000000,0x2000000000000000000000000002082040554045504000000000000) :=
  ck 20 "KLZysmxW0ah2NY05SnOSyVymeHDsfFLkblMrjLY3I0uTypZZVhY+MrjOM0LcOZxVlTYfiWXMmU9CtOOllOUsY+Msyq+UcjcUzGrG4txakm5cVvKFw+SmSO3FhumPkzZKHjR4mfFkpnsmODsX8mpmZMqp4sOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_71 : C (0x405000000000010000000000000000,0x2000000000000000000000000002082040554445504000000000000) :=
  ck 19 "NB8lcqllHlXJjVlHNJxM8aXlFjtjQ45yNjU3DZTspo0eypWVD4eUzTj5UzJwzONymWUzPjLKWjLLYzGsfIdZHhljSvKXjcYvGkuJeMy14rTKcsYnONhmcpy40uPC448WDprispvlSYy8mYcXK8jlxmTU4tLyVhp40aY8uNLI2/DScol3Doa7jKw2lxaVPIbZONXisSnh8PjHHJlk3Jjsk64csVinSp8pZOMvDRyuTKo7JjmVHeSLM88NORzjJpxqco/KmRbRleRyxsTK5cWNpnGTjk/hssbFZkrHFedJmU42ZMnFeUx3lUlYc3CXyorZixyfGZhyp/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_72 : C (0x5000400400050000000000000000,0x2000000000000000000000000402082040154005500000000000000) :=
  ck 16 "DGymsZpYnTnCy6UbFvDOZY2LcZU05MZylnxqNjVjDpyh9K4ZUxuXxRxxOWXJsY3JpO5MdJmOLwvxos5UccjN5Syjg7H4zLG0vKpOMcZeTGXGnYk8rGjWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_73 : C (0x10000005000400400010000000000000000,0x2000000000000000000000000402082040154045500000000000000) :=
  ck 17 "NGZZxmNWY8sZk4yzlUayeHTJuFynhrMxacW8ljK44zlZNkzlKody0NZOeUjylZ0qHmV8k2Y2Mq5MyrGLiy5XKHYryZZONyaOeGsjR5cZsk5hzPjUbKZyym8TOM5HR2UtYcysmV5GZdGpcU2OeMbDo5k8aWeRox84dFsvGlHSniczFxmmZco3lMyylcplnKoy4zypmThzljw0rLJuHR2WV4aXJaNmcXI+J0aweR4y/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_74 : C (0x4000000005000400400010000000000000000,0x2000000000000000000010000402082040154045500000000000000) :=
  ck 16 "VHKHONFvJk2NS5VKcrPJqNyUxO4ym40xfGTk0bK4bRssancY45NG5jM4bkJc8plZXLKjfDllMuNSZcZh+TJTy8mMyTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_75 : C (0x105000400400010000000000000000,0x2000000000000000004010000402082040154045500000000000000) :=
  ck 17 "xsY4sm5SjsrjGnw5h0byMeOG5KZJx8mPJnjGdFU8yh2HHONPyai0O2UPJ2ZMbSxqWc40yK4zw/KOMcjcWj5TLIeVGzyot40srMcHWlbJZjnC55RxsZOXxjlGs40nFOOypeGxyVKuTOHHxZFyuLKlePGY0jzi5TLMT8OWU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_76 : C (0x5000400400010000000000000000,0x2000000000000000004010000502082040154045500000000000000) :=
  ck 18 "FMqccjiyPpTPGplMauTclidjMnIz4xzkDfFeM0cZsWZV4mXSxxqVxqH5SyxG6XB4djcM04rYxnD5JcnhcH8oZtjYscbGWfJZhs40S2VcvGVGXk2fB4scqZnjJlspHZY+GV2UmS8ppNjU8HmXjMSzlNhyeSrJ8kzlUHncOU2YzjUOly/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_77 : C (0x85008000400010000000000000000,0x2000000000000000000000000402082440154005500000000000000) :=
  ck 17 "UrGPMaK2VjYxxh3I7yo1jMtTDg6+LMxZcrGN5J2LcHYm0eKzF41yaKxuHMwrqHwxueGyjxj4M8pjizxeVcmYcq5GzLhbKdGlW5SuVJ0v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_78 : C (0x85004000400010000000000000000,0x200000000000000000000000040208a440154005500000000000000) :=
  ck 16 "UxrJk0zjK08mZLYzjJPKi8aNPkPYVxWk0d8jlOLkHj4zDbE25FyeSyPD4sscnCx5fKOkrZZRWHsmPHlHGeUnFPG8OkjsOuI+FovKNyUfFp4plZw3JOfB5Mly5G5UpleHJNY8PGNnhxxplxo8mf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_79 : C (0x85000000400010000000000000000,0x200000000000000000000000040208e440154005500000000000000) :=
  ck 19 "BMayxOVwT4TuNGbDWU44Xw2LWTkzHjSeVw6mMbmMdG2VKs8HOYcX5KcZZLcjnGOQ8fDGPGU/GkzTSblRnkPfGjTiczkbG4crGYx41yuSzKleMcTocq8Yz8jjNlYzjHNGlE+TynJN5RcqlwuJx3KOOM4svGaYPZxmUsbkPjPGWTNjMuUteSxj0sOPGOYbck2TMW5ZylmTeHTLKnKYvGY8TmWRuNLK8ZNpNmMdylZWTjT5MnKo3FaVlxirHkboTtHxS5UyyeOK5Kzclox4o8yeDycjRtleRnyOWTOTM5HJw6ceGcZxp/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_80 : C (0x10005000000400050000000000000000,0x2000000000000000000000000482082440154005500000000000000) :=
  ck 16 "FRlxjPGVHci0eMbI8nLko5yllZw455RmNxqmM/JWh2YbRmNbC4+UjdyaLZHQ8OPCbTrlRxhryWSy5nFOWN5LItcNY4W3FkzOL5SyWlNOZUnynKY5Uq5WGy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_81 : C (0x50005000000400010000000000000000,0x2000000000000000000000000482082440154045500000000000000) :=
  ck 18 "EyayY2Tw45Ks8OTjQ8o2w3i5HKlfFS41jgzsNOGPyk+Q7hzg7MVkXY1wzuHFM5DjfDlTyVcNcp8LWMp4POS5KcjLPBO7hsOTVxTuTcVMyuMPLYcxsZlVypTjHHw6hyzHF+VMxmWSytOTH4y8jk2lZTJ5Ryhsxp2PJpjZZQ/jKlVPGH4sk1jLHjsWM5MfJmOQ7J+KcWjnIj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_82 : C (0x10010005000000400010000000000000000,0x2000000000000000000000040482082440154045500000000000000) :=
  ck 18 "DPKLSuM8lnFpOhPZypTJuKzLjYtJTnKeMZXGY1ncNjG1LGypuMZsXjLhbMybyZK1iofJypaPkyrA+XOTMzE48jouN5UmS5MWy8TjK5xOfBnHk0YvC8YyuyOjXFk2HPjI5xhvxlg5pO5SybJbJ0a4qxypOw048qKzLhjzjT4NwzHw2yWWxWLlY15GcWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_83 : C (0x4000010005000000400010000000000000000,0x2000000000000000000010040482082440154045500000000000000) :=
  ck 17 "NHKXJllyXBcZ4zxhsc4snGZyU5nlRspwXkbK8luRmY8ZwuO5FlyM5ZcmW5GR3JVlPDos8Oiysl/KOM4dLJws5NPGx5LG4wdmTyZyNuUzGcNmcOfDZE8xHPDYs0+SxnhnJsk8pTlfGjlMp40YzxmU4XeMrJiyujckznFTo+GZnGbJliabG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_84 : C (0x10005000000400010000000000000000,0x2000000000000000004010040482082440154045500000000000000) :=
  ck 17 "FybJOVMmSz4lPG0OjZ4azyZG4ngrPYrxRluYceM5LRjPDjyjyWZjeUq0w2U5S/KlWFXMmXkqXD8pSsbiuaTFlyWNjOOM0w3i0pzxY1mhccpvFmWinG42VMxnH5NFk3KnGYtHhsfKMbknJ4svJiw7kZyyk14mcZyWR3xmOUzNlPB5Y+Mxwx4rZcNk5NcibY2Tco5TK5jHE9kyyzxlHJuNM+HFyXKZUx8mYxvKZNjLM8i2Nh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_85 : C (0x80005000000400010000000000000000,0x2000000000000000000000010482082440154005500000000000000) :=
  ck 18 "MdDjG8jhrlyjMyNkbyjXjUjyOmbxMeUspZyOco8OWSd4ZOlyWT8D2OMq4sZN5RmXwzlkuMydkjxbFaNy5KY8byi2M4x2NLGZ2Ym2VJmcVo7J4qPDotpzxhbOMeGcmeKlHPKi3FkzG8WThpyuHG5K+DcOymLnHJOMm40M5znJO5GcpxnGWXJlM55DqUrkZ+KcY1w42dKqsZUnjyOrJaLlTG5LH8ZWVjkTZXKeHSs4aGblxZOMZ8Ssx4seHxmNYzHKZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_86 : C (0x2005004000400010000000000000000,0x2000000000000000000000090482082440154005500000000000000) :=
  ck 19 "TDw2TR48R5GWPGZaS8couuSZlcY8bKnDobGy5nk0rGyjXE2TNZR+NTFHOY3GOcXxWk0LspyWPhlc4xyxyayLmfDUzhO5jJfKVk5YnLFjcW4tKmo+LSnZHK5HMpsMuVnPGk2NLlKxWxcNky5njTFpZNOSXyljYzPGWNmNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_87 : C (0x2005000200400010000000000000000,0x2000000000000000000000090482086440154005500000000000000) :=
  ck 15 "GbKcWNksvGkeZHPGY4mnKeTKbjJZPGcayrjMvE2UM2T2MZfGjjZLKnTKNirco04eM+MPJOPJVrLlKVnKM8W5RyXGbGYy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_88 : C (0x2005000100400010000000000000000,0x2000000000000000000000090482086640154005500000000000000) :=
  ck 15 "McjPI2TD8Y6NxmYqzhXLPI5OFw84OzJOU8lk3J40lzLjJmzJiuM58mZOk0eRck8uHOTDyympVPKbDOXjFyY8qNZxuHKpWypVwpPkfJlPGkuf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_89 : C (0x2005000000400010000000000000000,0x2000000000000000000000090482086740154005500000000000000) :=
  ck 18 "MZypxTymTWVMsY3cayMZ5ZxYV2ZTxoxeM0Wwx5eSzI5jHxhvEr4LdKPxYy44yuTMZsqM5jcspZktjniNy4XDsmljPxmMzOU1ismlbhw7MqleLK0fGS4zpLE64bDaNHymXjHNQZs8aZh5GXfDahypbhmc5MssW4nUcpTilzw5bkk3GM4l2cpY5XlKccOpLxlk4zPJuMmdDmVyHWNhzHxnGimcx5JseNXGNY5T4HlGecaTLOVcTmYzf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_90 : C (0x400005000000400010000000000000000,0x2000000000000000000000092482082440154005500000000000000) :=
  ck 19 "DNGJ40tOVxZZMZnHyU5pOMZ8NKZZxyaPkyrmUjc3KkR7J5DYq8GdmHKfKTZleImcZnYtONHxO2UyxjyTU41lxSbo5eFnTDsYptlHM4zxorLYq0VbKnlVitDnPDK1oOcuU3EtjWMzlXlUjsZWcbJlaUnYadjMaxbw0scnG4XGXKw1nxZLlLlUtkjvGRx42HJ3IzYxrYsWWxnjLI7fKjknTGmS5UvlUynGcrlRlPDlyY2VKXljJsr4xmVkjzjxnhspxOS5J8ZTjyM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_91 : C (0x10000005000000400010000000000000000,0x2000000000000000000000492482082440154005500000000000000) :=
  ck 19 "EmcmjZktJyNvIo3HGp4c2U4nGdOMmbKZFcrwuRzuUcalrwzh4zjMlycng3KzyNlTKXkckdyy8WSc5VFsmcrjKVyvCccPjZMlymmUzOUzTjNlNcpkssuSNy4szlZXDljZY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_92 : C (0x5000010400010000000000000000,0x2000000000000000000010492482082440154005500000000000000) :=
  ck 14 "BGxWcmWVPJkdjOTJsblMVxXyZlOG2Ng9K2Uay5TTPJjK4XNhnTOHNKlxWlWU8VlZk5T8aZVjkzGzLjQ2f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_93 : C (0x5000000400010000000000000000,0x2000000000000000000010492482082450154005500000000000000) :=
  ck 20 "RzDK6xmXKsouSrPKjDZ42cLWZkybGlXHlJZcWsWZ5MsylZPGZNLyizmU0vJ4w8qLnKqbJ4ayyYdHxlsxYXOYd8pMqnk6TllTRpeHRsjZaTZWcjY0x2VirMj8mY2KbcmlmW4mck48spxqk5WnGZZZ8TljJtLipxsZnhxnZWKziWmyo4bcG2eTMbLGsrGaNsZYlk8+TMWnJnKZWyyrGiz4zMxlmXJsqc8WaSsbkZ0yo0vGZaXjRrJqeG0sjmPDuGWVxyp8SdKZyHSS8peHxmHeHMuUzJsqY2PKmozmVcqaleTMmTrI+TMNZzI8ZjOWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_94 : C (0x5000400200050000000000000000,0x2000000000000000000000000402082040554005500000000000000) :=
  ck 18 "ES05NxixyuGxrlLw2UOc8k2LljLHSZK5U40+MpLZSbZRvFjw6Yd4bBzycyNh8ZvJY2DZjcNrkuNGcZy4tGpOcLLjWXklmVyHpSvJo/KJ5iY8k0+DsjjzGMtnGhtlU2UrjPGPGHp8qjWI3GxK6cO5LGVjOMb8ZLjYw5yspj4csbJaZXlRONZLngzi2NxsaZxjOLGj5UXf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_95 : C (0x5000401000050000000000000000,0x2000000000000000000000000402082040754005500000000000000) :=
  ck 16 "HWVcmmdFY8Zk5RslsOuLLLKfGZhuUyccTmY8WLbjUbKnDmWT8pkOPjSskx3lNEtnJplTynyS2OJ0sxljeGccZTGrjeVNJlXKZxpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_96 : C (0x5000400800050000000000000000,0x2000000000000000000000000402082041754005500000000000000) :=
  ck 19 "EjylpXI0eJfJYxpeMsxm8Uc5lcNmNli08YejkrHKk7KUvhzlTK1IVzOTOTLHxplTlT8YybjkcmN2UZPLxlZjJeVRrlGZLxnGXyNOZM42LSWN4sbJazGp5UymyOZNOyvDpWOMpxuMaWk8ZWTjyi2U+RyyZyLW4mZWcqk8nhxlOcaf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_97 : C (0x5000400000050000000000000000,0x2000000000000000000000000402082041f54005500000000000000) :=
  ck 19 "EyqZWmMXco0XHOR0srKeLcOMbRy4tRsi5fDjlMvGQ+HONHGUx2ocW5TyamOXkxxOamyLlLE54y8NlPJZpJ+MeJ0NOGx8mWHlKyXi0nypRcox/GlHZWVlFs/JLG4pyNxmyHeNNGplVDWXskbXOSlmcmzlMmcrKHk4ZxnK8pE5R8k7Hg8sZfksqZsaWNorVKtxMmeU2HLxTjUO+NJLNlTPKZiuMeNyjTB3lDxlZS7kvGVky/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_98 : C (0x4000000005000400000010004000000000000,0x2000000000000000000000000402082040554045500000000000000) :=
  ck 16 "SxjwblU8mHg8qyxuKrKR+JsmXMM8aTj8k6DcTiyd5RsaM+NRWzxJ44tHMaw+LRxYuVnK5FsnGNlbypZMzTjNZYxY8jclmZZUr5KORuGZ3Rrhw2Y3Kmhc+TSalXk0OPBtw5cpNMsXmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_99 : C (0x5000400000010004000000000000,0x2000000000000000004000000402082040554045500000000000000) :=
  ck 19 "DDjKdlNkzDxnDleTUrHFuUOcuSynLKy8i0tLGni2Mypx4dLxVqTmVScmecmKpTkq4+Kk2LyxNmFzG8LqNLx4cZsYsdjRvGTirjPi0xh8axajso2ZcmNlFrR4ysvkzRVjjMzyOmS43JOXxZTOMp5GZWRsvKcWlD5jT4w9DPJi9GNWU88OMw7GuZRlZmcZk7ipYdxk+RozxmceMbKh408jyWyKyY/IXlKyqVnkvJmZM5HHGTmcyeTJbHlLPkZyZk2Hw5WV5JcmPKM2NcLOV8lSPjYzFZ4zGNyY7k1k0ZG8bhrCeWTirxnh0otjPKjisqfGYs2MmW4sqXwx6Gcbh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_100 : C (0x5000400200010000040000000000,0x2000000000000000000000000402082040554045504000000000000) :=
  ck 20 "BTMk5lxmUcniyPHGZ8VY0rPE4ydkXGxWc8pmGxyeKzOMeNMZcY+U0qyeMsZ8YzZOLMpbw5WSxqPE8qLjwrM5rlGM3E2M8mZWLspVGNyy5eMNsNpnGcON5DlTnFmY3DGzOK/KWNZZSpnGmVid5SllleRmxNw0x+GcYzykbM8U5Z8WNo0nGzjSxyuK5GyblJmS9LFclOxNlk1eRcOGfhrDcY5l5GtGPDWnFWXFljM3IsPvKThxPFWxm5TStKlcayo2uMyZeRw2cTLnKmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_101 : C (0x5000400000010000040000000000,0x2000000000000000000000000402082040754045504000000000000) :=
  ck 22 "BmciyynjYfDqUxcY+TxlM4HbE2PhW8Zi4zKOeJpxljwytjL8ZMY6HXmKzGpXKxpXiVofKXF8OHlmUxuRxeNSyaS5OTlxi6IrFfKYz6F08ZZK8Yy42MyeTG41J8LjZlM1iyw54bK8OlXI1jUyylnjlJzfDGx2MnMY48nJeStMo8TnGHZR54zRovGYbeRcWOFtxOyOZlHMT540joy4cqNynlyWoyeRyV5HKHh+Fd8jHHoo8zjJhvJspjjXDZlkkvGe4l0OSyy+RsTjSyml+LDsjVmXGpjHyNJbYzJ8ZWNNxjmmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_102 : C (0x45000400000010000000000000000,0x2000000000000000000000000402082040554045504040000000000) :=
  ck 18 "BSspcrMYXC7i2cHMuZcZWHTnFTOMzkpzizJLOVxvGZUeMlPkzMZyHOM4aPL4dHKkzl4ZpK2UfKY3InrkPDbGY2M8wuko9kyzxYsfC4eHcZZ5VMaccXI2PJY8mZSk8vKMp4zGfJHYy0w7h/GHaUo8ay4snE7B5iy5WRdGcuHKficOTw45Mbcg+R45VPicssZcWfJKyaNcmWWVwXrhsNxp5P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_103 : C (0x5004400000010000000000000000,0x2000000000000000000000000442082040554045504040000000000) :=
  ck 15 "FHRlclZcYzi4cmcqrOGxjHlyw7lUWmXGVjsZfJNjFG+JXGkyseMrxmnyWaHilceRssOclkbOHkt4xspsjaMfjHJYcuN41SG53"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_104 : C (0x5000400000010000000004000000,0x2000000000000000000000000442086040554045504040000000000) :=
  ck 20 "RyWcpZYacZxVsmLkz8ajTlh5lSMuTsjTcWZYeLK/EeY0w3lLSOVnKZcTjmcTYr4WPGyM4suSq3jSyTynjFjclbSOWS3w6pGpqPGPJnhxcmskncaLjjeSXGwz4zMZOVS4rFuUzJZfJmNjHeJTh5Ym5RuNF8qG08mZYrhbLg9eUplcpHY8onOSzxjmWTTisxuKcqzh/JjWMl0eNHDPJsMdm4nKo4vJZOPhbMWljuHKVlnQznEdYZZOPNjD8lWRnkc5UzPlHLKWOmFzHKT4rMZ8NlR8pZPGNk5TlkynJWzGeVHKxp8ZlSrEeWc5UeLSWcuMxZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_105 : C (0x5000400000010000000000000000,0x2000000000000000000000000442086040554045504040004000000) :=
  ck 15 "BLLE4rweVmVGw18Okbjxjhj5GbYsfEO6YzYeUbOLB6HynxpTGjPGkc8Z5JjaxZxmM+VGycXjP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_106 : C (0x5001010000010004000000000000,0x2000000000000000000000000402082440554005500000000000000) :=
  ck 18 "MnIZ2XGkzgvKbDjbyUtjOG0a4dI2jXkyyyPI+MrHKNyqeUsZyLNjDXeMzI1cPC5LisuZTxkwvOTMjZ+UsaZyo8ZM40vFZGyvxWhmNbk0qLPJbkZKfKTaZ4rSwribXGNlZcpTlfKM41TLjUuTkaK+NRxyZsY6VnxOWKnKnimcpw8LrGY2NYxvjDlPKWSyW8lv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_107 : C (0x105000010000010004000000000000,0x2000000000000000000000000402083440554005500000000000000) :=
  ck 15 "LRcyh4XlHyWOh5Mx4cXJxqT4akuLyTc5RjOx8aK40cbjSrmVHRmXLOLUVZ4aLzwrlF4ZmsuVJeMnP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_108 : C (0x5000010000010004400000000000,0x2000000000000000000000000502083440554005500000000000000) :=
  ck 13 "IzxxmGy4cyfIeLONI3jJ0rHkZx5GtGPJZXxlYyuLk4w4+THHyi40px4nHLjFNlPJow9y5K3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_109 : C (0x5000010000010004000000000000,0x2000000000000000000000000502083440554005500400000000000) :=
  ck 19 "BKOXKxmaS8qLOTK8ZR5GXFuUfGR43BuWYzmMpxqfKOZaMcPJ8MymR8WWZ4WVsyyY15LKcpnDw8xmLZPFjOJyfjSPJjyLxjpOS4zGTnjG3GU5SZx5jGzL40jjjHZR3B2iy5DuLlJsXjJm8pFbYcWlxnOTF+LMo5yiZ2nBzhzwrZRuMm4+RsrGk2SzjcKdlKjzlTck5MxozeTFya0lj8jKyxdlLiyyPirPyS46TOTI8eVJZ2MPFnKqMzxjob4cWxh5Y3JjZcqaVZLNj4sNyh2yVmMy8aJsyW/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_110 : C (0x5000010000010040000000000000,0x2000000000000000000000000402082440554005504000000000000) :=
  ck 18 "FTMmZjMxnLZjVcMbFzmxpizkzIfkOF7KyeNLPKk05UrHMYctyuMxckxuNlU8VlHil+LJbI6TxSuZymHkuUc3Do0blZkWzcM4y5fGNKOPNlMdjRw7hpWTM8mZaR2Ph0ysOUsW8aaVlZRPcUbknlTyqHMy42CeO/GLYsZ4rSV5SSvGmTK+NDqZNyjnGjMnLDOL4qxvlSSasmvLKSuRnknJz5TVKcLeVNGXE5PFWVkccWnyocuyonkqscyarxWMyK+JyL+LGNlThyj8HOU43GVMcXxo4dFvyLlknh0PJcaXhuErHlyjHOwZ55RnFlivOLUrMovSMuHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_111 : C (0x5000010000010000000000000000,0x2000000000000000000000000402082440554005544000000000000) :=
  ck 18 "BMoOdOPDsNizDl8qLZQ7JmO5NOGZlPRo2fJNjiTccZm4ZnHiw8lOM/DYs45GxxcccrkXHQ5WVdHjJXyZVMbOSblJzFuJysc4OyyxnJOMeyOPI0uNYaeVyjpi0ZyvhyNyp8aKY5xjyMnxM6Ys2KpXkyeGacpYt8NjZZLY+KZypPFNlE43yNhXVsTYc0k2w2+GmHONZktLMc8iyniuU8lk1kcXKuLUePJjR05Ycx2NjeEzsi8xkcmzxSZynlM5UO1GeNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_112 : C (0x5010000000410000000000000000,0x2000000000000000000000000402082450554005500000000000000) :=
  ck 20 "crSi2NpSzyk5ZZPGbJJysZmuTGzZSszkyxk0bxsafIcl4TsxOUaP4XGyVjZT8NmhzlM2THOFY5HOYsclfJi5ymYx8jYuNxi5TJuHHjXlGl0pSuySuM8pk+GmOTGyuNw3GkfipxvKk2KcTjOHGn41HFblUHZyq5LFf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_113 : C (0x5010000001010000000000000000,0x2000000000000000000000000402082450554405500000000000000) :=
  ck 18 "EmMZxvB6TLJnjMqM+LGZcuMarXFJnonIw+UuPKTkz4xTymYtlKvGOnlGOnGkpnidxhyceFO3B4h9jUzykxPnxI3lh2GNjXjhxZQ8a8N5LJWcabGM8aTjMpPeGi43GTmXlMOxlZlsKPjKbDmeMxnJuTN8jlR2M0a5ML40yx4aYuK8aZyWeMcNjjZUnjGfjSxotocym8Y2VXJZUcrHjSczlONDjw7E+Gcpxl3JlLZMV0V5NKp4clpG+VMjcZ+MmpVHxsVo3LKhxuxTMO5T8jaUeMNjXJHK4yLxyfI4WeVTkr5E1hO8Y2ScZuJyaPkXGfJoxsnjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_114 : C (0x5010000000010000000000000000,0x2000000000000000000000000402082450555405500000000000000) :=
  ck 18 "BIuNPFxVIzni4WNkvicPHkzDsanDmMx0+LMOPMY5Fzxbw4eWTkONXI8lkz40PjKbKxxZkbL8HTi4rNlHGY5WXGXGeD1Jw6couU5LcG5llVirTxjY2TMbmeSXDbJcjR4yTZmXF4crK+GccSc5sNxVpHkbOC58NZGTeHTyjR5NhX8ZZheHG0LyYfJjMvJWHLj5SxnFYVy8ZxZPijHxajcYnHnDosX40hm8NF0V8aWTpVlZMpxfDmItyeUXirGM84xpych7hxpYz/Ixyso+JcVeG0lZcbGUeeRcymcZk8Y1j4bGTOLf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_115 : C (0x85000001000010000000000000000,0x2000000000000000000000000402092450554005500000000000000) :=
  ck 18 "HJkxzlkseNw2VXI5WMnK8mqUuTNkxuMrjFyYzORvE6cZZNcljjHho5zjRbJnGuM+KR1jcjWXDOLT8KeRcx4sayp4kePDZeUHThZzcaaWR8Y4tTjHHyZi0w+j40jU5h2MbnKZmcNll8i0uVTMo6cZXko4sj8Yxz2GzG8RrJlxk2TB+HLI/E2NHMLzkos8m8ZsYtSlnjHNkbG+SOxOxmoZ2Y+J0lcjspjZU8mlp5Jsv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_116 : C (0x85001000000010000000000000000,0x2000000000000000000000000402092451554005500000000000000) :=
  ck 18 "EcpnFpMrylOPJMPHjHPGVjSpsXifDSUtcsbhlyk8M2MTz8ZjOGaeRrDRuN4ZbKObJY+SUjexZl8kdjJuHSNeMnjZUy2VLFVjXxSblRyxjZUx+UxljTjXJeLHJyaZkb4yU8l4sjw5kxqbiWlPI8X8ZjllEvEdkzeB2ycHKznkZxycZxjqNyjlCtj8OHI7kY2wexuNLGvg1sspo3FjOTZpLylk0+TMyVlccmozcmNJymTj5KsmcfKmnKONocuL8WHk4bQ2xuTOUjxWw2NxYdf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_117 : C (0x85004000000010000000000000000,0x2000000000000000000000000402093451554005500000000000000) :=
  ck 17 "GyxYxuJzlicTyvGNYtWNPDMwqc4z4OceGtMY2S1xkbHj8mJ2Y4nMeGw7LjThxuHGxnHB4mfhycPE2lTw5S/CcZuU1Ujw5jeRpw2w8Zp8Tkxx4lPktJqNxjsqHGdHjFx/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_118 : C (0x85000000000010000000000000000,0x2000000000000000000000000402097451554005500000000000000) :=
  ck 19 "RxMdhydiZy8LjylWUzgfMk5PiqLdINzbGlLg6cmcnlGw/KpS5kHWVsn4wtPRkzZD5TxpkcbjOTxksuDJfmLMpOcmaZxyDs5Z8k5aMvhyxYOPlWTI8XFl8qozlMqxbkmOXL4bGXFo0eG8plHOUW40sfCuLk2LE4+VYXypkydGpXlZTTZU1i2D3GOMxsm5FOcOXjJyuTRmWnDqlnKMueNSso6U3GUzo8lmlZXlHMo3DOVjQ68payZT+KZlUbORNlyodZzxi8jGPFeUyOeRsbwrZYcp40ZlxPIeTZeNGxqWOxj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_119 : C (0x10005000000080010000000000000000,0x2000000000000000000000000482092450554005500000000000000) :=
  ck 14 "FMMfJNmTOY1Y0cqV8lHlTLIvlTVJeHRcqZzjKUexzFhui+UynLJNWsmVjlNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_120 : C (0x2005000000080010000000000000000,0x2000000000000000000000010482092450554005500000000000000) :=
  ck 18 "BKmPSpaZNR4rSLlyjl8mTpLlY2K0lZHyNw1pYdLGuOUpjz4cXJsqMdjcknsamG2ymWM4n8FXOR4m0mjGy8mNktxY2G0vjSpdGMeyizjK5KcnZUx8Yx4pcXh4fHklssaNSvFpY1RtlNkZxl8NljYqPkyz8jOizSZsabkuGxxY5l4w5PCyfDYs6UO8YVsmuQvHK8qpVmUbG4bPkPDlk8MxnljjNiMPnJzxLKjPGZyuK3ktGyjZHG5NyYzOND+F0pJ8Y5Jsrics+NSibwnsqYzxmk3Ki2Ojf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_121 : C (0x5000000080010000000000000000,0x2000000000000000000000012482092450554005500000000000000) :=
  ck 18 "BLMLk4cyFeMy8hnkvismsWKfJhzY/KWNxWYbcRsecNGYeeHJzKSuRsc8aGuDw+UcNl+TSrKNpXDZO4tGykZ4ncWyUz8YPpTNlQ5zjI8qVlMvlMOcYVxnGqZTleTLF+RYs6R8U6uJlwbjcZrC2XGmVRuHLFnlcWWONKyNy42VT4NxjNlLPFmLVOUybNyZjWYbTxjjhZ1yizizh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_122 : C (0x5000081000010000000000000000,0x20000000000000000000000004820924505d4005500000000000000) :=
  ck 19 "KisVrzKY0mfIxziyrk8TmTKNm4HZseMzKOTws2VN4zTFyh6MzhxpfI4Zk88pWjT8qkzjYyy4my4a5BexplyPKWjU7ItlY0fjDPFmPFjjLcnJYuTF+RtI2Wywsbi2ylYvGoq3hw48cMlzDj2h/I2mNk0yNuRjxL4xZpONMnxmlnAzznkyscPDnJO4WsLcuTGZWNlh3GPD8lOHNhcY+DtKcXlLHksytJVWT40wu2TScmJzH5KTZRlx8llTmR8af"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_123 : C (0x5000180000010000000000000000,0x20000000000000000000000004820924515d4005500000000000000) :=
  ck 17 "TMi48kPZHDvDONpZJOcynxjOLF4cuYtGZxcm8qWZMZzlMyrh0OxayNOYdsaksdlHizfFlDxk2Kdxos4zZG0zyZS+NRs4kecUrsjTjcZjjlZVZLY4xWZybxWRzHk1Dy/DOlmRpNzKOmZyR414m0pY+GsylyWLcTh8HkbcWNLOSbGvxmMsrjHkbFxlWSyrLjJ8jLbGMuGw3hzistxmZkZymc+VMmw2cajcajOJbLFbwtlRl4cvGMnF5WNlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_124 : C (0x5000080000010000000000000000,0x20000000000000000000000004820925515d4005500000000000000) :=
  ck 16 "Kwzlg7zJJ8TmOTmRtKy8qKcJ+JczlRrI7Glk/IsbJWNjyhuNZyYzi+LJyHycqpUuLOM+NJjxZsqU405izkk8a5OUZnSfEbHjKxnS+ScNhvGhPOMPKW5M5Qdjy8amxji05Gy0nizkcmyN/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_125 : C (0x10005000000000010000000000000000,0x20000000000000000000000004820924d05d4005500000000000000) :=
  ck 17 "BXSaNxUTG2Lkty5LDbYccqYzS48eRZ3BzS5JZlnM5Sxx5RnDY2Lxoy3hcxyOU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_126 : C (0x2005000000000010000000000000000,0x20000000000000000000000104820924d05d4005500000000000000) :=
  ck 20 "GsZlJ4ypTl7I0eNjUeMyqeGmzLjKzlKsxozclTmT5NKbGyjcZZWNlKNnNljKfKZh0qeSw7HmSOH+TMxlWcpXGXDmVcUy2Vypi3hY50cTjcppTLyWVL8NGyZzh0Z4lscmw5uUbLMmybkZcaa4xhzsGtyNZ5RysmNYxXPKLnI43Hwy5lRZZpaeMmHynlSOyB7l4zNMY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_127 : C (0x80005000000000010000000000000000,0x20000000000000000000000124820924d05d4005500000000000000) :=
  ck 18 "sofGYdDeLjRO4xZi8cmHyosxZ7yaHlLJnKZHY+NKjR3IeXJpUfhVzGZPHhcY2M43E45PDnI5MWzisvxUbTLlZHHjLJpnJNjS+Uyp5Mk7JWcaZLYbPKYt5HHFnKaUfGitnk0scotxlmTJ5My4ZytHlxaLhWeMrYxvxpSXlOLhmyXFjHH5SZyo2WONcritJUyz5VR0f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_128 : C (0x5000000000010000000000000000,0x20000000000000000000000924820924d05d4005500000000000000) :=
  ck 18 "MpY2TypNmPIuMrizivKZjKTS5LZPDpVk+RxXIs7DpWVZLlSsXlLLJk/lLGck48qM25DmR1GOXxmjNJeNGNPJqcbwPS4Yzwz/DqM0zOSbFwzhj4zJ8WeNQ4uHLyY2si8OXyUceYyNjMb5DscYmyVnmcuMnDyNkuUO/GG2LHixjzjRqf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed0 : ClosedState 218 (red0, blue0) :=
(br 74 (br 122 s0_0 (br 102 s0_1 (br 82 (br 94 s0_2 s0_3) (br 72 (br 100 s0_4 s0_5) (br 132 (br 100 s0_6 s0_7) (br 52 s0_8 (br 32 (br 162 s0_9 (br 172 s0_10 s0_11)) (br 42 (br 117 s0_12 (br 77 s0_13 (br 107 s0_14 s0_15))) (br 22 (br 162 s0_16 s0_17) (br 77 s0_18 s0_19)))))))))) (br 76 (br 50 (br 82 s0_20 (br 72 s0_21 (br 77 s0_22 s0_23))) (br 38 (br 82 s0_24 (br 98 s0_25 s0_26)) (br 80 s0_27 (br 26 (br 82 s0_28 s0_29) (br 32 (br 34 s0_30 s0_31) s0_32))))) (br 78 (br 118 s0_33 (br 100 (br 66 s0_34 s0_35) (br 88 s0_36 (br 115 s0_37 (br 91 (br 121 s0_38 (br 124 s0_39 (br 136 s0_40 s0_41))) (br 82 s0_42 s0_43)))))) (br 80 (br 90 s0_44 (br 54 (br 92 s0_45 (br 102 s0_46 s0_47)) (br 66 (br 100 s0_48 (br 91 s0_49 s0_50)) (br 98 s0_51 (br 82 s0_52 (br 70 s0_53 s0_54)))))) (br 90 (br 79 (br 44 s0_55 (br 26 s0_56 s0_57)) (br 82 (br 66 s0_58 (br 136 s0_59 s0_60)) (br 88 s0_61 (br 94 s0_62 (br 91 s0_63 (br 73 s0_64 s0_65)))))) (br 118 (br 82 (br 94 s0_66 s0_67) (br 66 s0_68 (br 50 s0_69 (br 70 s0_70 s0_71)))) (br 82 (br 94 (br 66 s0_72 (br 136 s0_73 (br 146 s0_74 (br 116 s0_75 s0_76)))) (br 115 (br 99 s0_77 (br 98 s0_78 s0_79)) (br 124 (br 66 s0_80 (br 126 s0_81 (br 136 s0_82 (br 146 s0_83 s0_84)))) (br 127 s0_85 (br 121 (br 98 s0_86 (br 93 s0_87 (br 92 s0_88 s0_89))) (br 130 s0_90 (br 136 s0_91 (br 88 s0_92 s0_93)))))))) (br 94 (br 66 (br 81 s0_94 (br 84 s0_95 (br 83 s0_96 s0_97))) (br 50 (br 146 s0_98 s0_99) (br 42 (br 81 s0_100 s0_101) (br 114 s0_102 (br 98 s0_103 (br 26 s0_104 s0_105)))))) (br 88 (br 50 (br 96 s0_106 (br 116 s0_107 (br 46 s0_108 s0_109))) (br 54 s0_110 s0_111)) (br 100 (br 70 s0_112 (br 72 s0_113 s0_114)) (br 115 (br 84 s0_115 (br 96 s0_116 (br 98 s0_117 s0_118))) (br 79 (br 124 s0_119 (br 121 s0_120 s0_121)) (br 91 (br 84 s0_122 (br 92 s0_123 s0_124)) (br 124 s0_125 (br 121 s0_126 (br 127 s0_127 s0_128))))))))))))))))

private theorem goal0 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed0 c hn
  · intro x hx hb
    have he := redFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red1 : Nat := 0x5000000000100000000000000000

private theorem redFacts1 : ∀ x : Fin 218, Bit red1 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 68 := by
  dsimp only [Bit]
  decide +kernel

def blue1 : Nat := 0x2000000000000000000000000002082000000055500000000000000

private theorem blueFacts1 : ∀ x : Fin 218, Bit blue1 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_0 : C (0x5000500000100000000000000000,0x2000000000000000000000000002082000000055500000000000000) :=
  ck 17 "DxsHpypLOLHHxo40cnitI55HRfGYuZSblPKmVNKXkcbSXIuYyn8jmNHYH5Jyo1jylmNT4cccckjbKeSbPDNh7xZozLDeD0TY+I6zwnZGsXLlRjZQ/yWK2Q2xmF+J2UXMmcayk4rmY+StJ0eNKRnC9xo24pjcxabGWSuJxHm4s8Y6NyaWR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_1 : C (0x5000100400100000000000000000,0x2000000000000000000000000002082400000055500000000000000) :=
  ck 17 "CVZi1MmpcON400s4nFyzFpvKjDyZM8nh0lk8pj5U8ZliaY1PlTFxozw1jR3g8k5Q3xWjN5HKMeVcqpTjK8qTJcnGfGZLGyvxmpTGnYYvMmNjMbh8Zkysln5RsmNwbkPHyJ5XGOfFKTnkynI3h5YsHw7JizmMfkxbJyVjPLGpMWtkz5GWjcZWTlPIOy5K8k5XinGnJjbFZTxk2kfJplOPKjGriXM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_2 : C (0x5000100000100000000000000000,0x2000000000000000000000000002082400400055500000000000000) :=
  ck 17 "bSjmhdcZZmcM2TacaTJ0OVeD0xOZyjk4+KNlPGKzxTZjHbGLk3jRjF41D8qNjjWVPxkY8HeUM7JjxLwr4hPyV5DsOmKzLjGfJZYy5SY1Z8ZNZVRfxZTaQ8yax4Zjypjc5NFeVMi2aPFjR5J4nF0axljn40xpYzkzPFllLTZLWNNxh45G+KYc2RlHmeKmU8vFGOsbxgxt5RqZXhXMb8ZHZHHg6smZ5ScbJxPjGPJxlsh4yuWTxoeG0nPKlMsbHka+TKdE5Yyzwy+U0MrlHnKcOwXf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_3 : C (0x5000400001100000000000000000,0x2000000000000000000000000002082100000055500000000000000) :=
  ck 19 "Sxo5LS8lZM8ZjY2GXlKymM48ocuPkxVlHPDblJsbLxWoM85UpeUnGZxpeUjyYuORsTyvGws42ZPgO2LcaZnCdZjJcVuRzxpU6TMuNGxlxllyNOVnjSjbKTvweTLG5TZFtFpMY/JWnlJjY3Fg+Nw5YzY5OUczLlNjGxlTzxWR5YzZMcPyajHhz8YdHhXPBD+HGWU3jKuSsaS2PKLSj2KTy+LI8aPGbFpNS5SZx40bPxHlpS0oT3IrKZ4dPGJ4mPD+SxqrGOZUzyOKN2XClnOMt4ccmMybnKWMl8mGc54Su0ZsU3I5TmKeMcxh/GVk5LxZNM4cecZVibHlC6ZdKs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_4 : C (0x5100400400100000000000000000,0x2000000000000000000000000002082100001055500000000000000) :=
  ck 13 "Clw5jsjOcWSrljlFpw/GDml5R8ZHKy5THJxjuRljG0mvk0nFynKf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_5 : C (0x100005000400400100000000000000000,0x2000000000000000000000000002182100001055500000000000000) :=
  ck 17 "JOyZjk8pDeMnjxmHYxsO8alqWHRnww2yeMjeNHEx4n5MVNjUjyOfKS5TcOvKo0h5jHxo8plPGZ5RsuRi8njMzD8mTZHHhzTJ5UVnDx0Y3GaMeTNw2Gd5Uk4yfK3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_6 : C (0x10000005000400400100000000000000000,0x2000000000000000000000100002182100001055500000000000000) :=
  ck 19 "BnMpbGVkdjOHSWTbK8qjDeNSyrK5HLGj8lYeDPJ8qQ8M5Xko5PKmFeXjMQ508k5ML4x2M8k5NZPgucYc4y0eUr4cyrFM8aVknLlPJjONG/FoZVtiRtwzbK8iQ7bCznhrSjWY1xY2NxOLF4zxjTYcnkxp+UqkuLPlRjjUa5camNyaPxjjmTlHDi5PC5PGLNnI2XFrg8ZjjjXDnhljyZacNlks4x8NuRiuVmRxs5K8MrYrR40bDjnxplZkxxnyo0p+HKVlaxsYZtjk+JxljH1FlZLyjYx5TxHyidmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_7 : C (0x5000400400100000000000000000,0x2000000000000000000010100002182100001055500000000000000) :=
  ck 21 "DGHwvFOcljOFcM7TwzlLiOnHicyWyZN8lZjkrjirDZwy7KY4yzPlG8TYVx5jY0HyscYekjyfGNoLmPGc8ozY+DZM8ZR4x5YbyNjjjPlMLONxpaiXD8rI42OHT4Yy5ZMnxmy4WjbI6XFk04pc4LnD8NY+NQzo8Y6VKXisZnHxoyeVF5RrLSN8k6hsWcw+Uw1yZw54dJwe+UbDqnJLjZUzsWWGSuVyTPhzjcZi4rMTyT2HaNknGpG8cp5HylpGyN/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_8 : C (0x1000005000400000100000000000000000,0x2000000000000000000000000002082100401055500000000000000) :=
  ck 21 "jM4G9G4spYzcmuYbFjT0VjjLyaMdWVxhn8aHOWGONyuUOUc8o4jyo0/FnGaK4cbPKoteGxyYuXE4c8ozuG0XLI8OeLDHLh5NLGvGOfFh6UmM9lTTkmytjUlVxrFY3Jl5RZcaUbyD8ll4xyWZcWylxa5UrCeRssVuUbDt8OMZxp4w20ZVj4ZnJk9jMrKypy8jOUcriO1Yyac405Mw5pVy8pRyuSm5G5DbIuLjeUZOnDuI3GuTLKhtXDnG5U1MjpTNHkw6O8g7jR5MzmHRszHxi3KYu5SybJObGWTYvGPgO4yexLJ4L8lYrDlfFKyuLLHJrJj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_9 : C (0x400000005000400000100004000000000000,0x2000000000000000000001000002082100401055500000000000000) :=
  ck 16 "kPg+NJp5FmxsVhvjKcqS5fGNiuLYbOTTGxZmRxj+Mx8iOeOHRXh1Rhs5yZifxWUjPmLxjM4XLkM7KnFjY1cZ5UOy5KrMS5yMvGU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_10 : C (0x400000005000400000100000004000000000,0x2000000000000000000001000002082100401055504000000000000) :=
  ck 15 "DRmWbJmWPDmxplHFfKmD4Z5WSylsZ4Y0yePGxWbkcbGNSy5ybxROl2RzOS3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_11 : C (0x400000005000400000100000000000000000,0x2000000000000000000001000002082100401055504004000000000) :=
  ck 21 "DGXJyw5caWaMxnyk8mMy5UYs8blDxPhVw1mcPZGYzyPLKahtk3KSeyY1kmL8ljM2RsbK5LKXE+VKzw2TOTNkOeNFjyHuMcLcaws4z7KLZG0vB6J1Z5DazFpY0puMs3DZLjHTwdyY1jY3isWdKzFoss0mTxfHcOMMc3GsHjZVPg5TjZR4yzTyNypR4zjPhXGaZyoj3ypSYvKXkPGqOTcjuUNOjxyOOeGobPFJyZlPOMycblTcjuUZUfK0aLNnGG2ND4cybjJpXwrhyxuHMvk00jaTSnySaXk5jROSx5cxZZPwrHpHGyqR3ylZWORni/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_12 : C (0x5000400000100010000000000000,0x2000000000000000000401000002082100401055500000000000000) :=
  ck 21 "BR0sTllTjVYdjR8kseMryHktk4bDsqK8M25ScrxpmQ7S4c40nMW4cdYcnLIrJ8lWHkbMqx5UVynhytxZDa5xmZ4rSNjyONw2mjJzlFyfhyOPFmVsWLskO4/GTk2DbhxoyZ4mnyOYy5xqaMVneKZTTlxpkybjR+J0NrGR10NkzOHlKx8ph0rjJxnhxzyR4058qMdjRnSjV5IvDssoXPhyypNsK4uyZPkysi5aeUlccWU5R8VC9jHyWQbx5L8lLYsmeDxtQx2bGeNFrZMywPPP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_13 : C (0x5000400000100000000100000000,0x2000000000000000000401000002082100401055510000000000000) :=
  ck 18 "BLHDnLGZHyHjspYaVyLZyOXpGcmfKmUY6xxjuK04s5McbDtIs7xHmheK5MeKXhxY0+TJsZrwynLGWYzxoa8ocTPGT5iYtXF55SmyovIeeRrB5lpLKrh8mVM2TjHxlDzI+HFspl4ayPJ/KkyeI1zIycW+RlG8WF3KPlBbYlc8NpcVv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_14 : C (0x40000000000005000400000100000000000000000,0x2000000000000000000401000002082100401055510000100000000) :=
  ck 18 "NRZw2Vh3DZPDpOVxLo2Mc2kh7KxuTJsO4saXJZ4sxY4fJmZ8qMxyXGeRnSrksw2ONLyWk7KOyk5UuHG/Fi4bMON5MnSmw4+LJ0qPKeNJjVxLy5UxOPBxeMz8k4rmDxZ2MaeUmcsZfGjFeUxx5Kpx5RyVkrk8OPjGyWMfGHONjyljJtirJ+McM6SV8aSblMlOXwsxceVLOL4cylf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_15 : C (0x5000400000100000000000000000,0x2000000000000040000401000002082100401055510000100000000) :=
  ck 18 "pjLlOUnFlMfB2eTGcWbxlZNmWG5Jl5UyKdjOcZrjKHweM8HHKmN+SmcqnjKHE9ypzw4zGbixY+ZPDjhtkyknyNxmWTOXjGccak4zw2Y3haWNw5XKWM5uLRxsmpYzOZPKpNyWZOVkXMuf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_16 : C (0x410000005010000000100000000000000000,0x2000000000000000000000000002082500000055500000000000000) :=
  ck 16 "S0w5PGPJjlHhjifGZw4zMbK+LGceHMk42xsfFmcmWMuRmck+R3I2LjD6HMbJv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_17 : C (0x10000005010000000100000000000000000,0x2000000000000000000400000002082500000055500000000000000) :=
  ck 19 "FKW0NlLTxWM4zkrSWblGvDoxrk3E6UNrGXlHwbix2Yyyth1ZRrGxpjHxnjRrJxoT4zeTKyPINzHheMs8OVNkXGeUMz8Zqh5H8F2KOPD4cmcHj40cpjH4xY4sfFkbF5eHFHWspLoecmTk0XKN4vI5TG2ZUz8k4W4zKOyZY8jZWTix8alhuNGX5UyyXJmHlUs8OZeDljcmZlPGlY/CZnC8Njxi41JsmvJjMc4bRysqTjHLnjMvkyzLFnJyk5U5TOxmNk5YxrK4x+HUlHjOUdjPJmVR4bw2jNYXZLMsjuVcaYzTPGoz5STxLjPGDxnOJcZhzx5SnxqM4NziTyeRqN/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_18 : C (0x100005010000000100000000000000000,0x2000000000000000000010000002082500000055500000000000000) :=
  ck 18 "CpykPzEzhyeKdizGOY8Zoscy+RjziVmZyMeNMmePgeJ48vC4c4tMOZnkpOjj4sciy8lpPkqysqHkzyOTjRnkscn5KY8nIbcfDSrlkac42TGVjcV5LKylbC7lTGcxlY18R6E+SHmTS+VKcaZWPkZmcceQdsJ2x8aVKw2lleUaZxwvhXSWsq4yWeS3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_19 : C (0x1000000005010000000100000000000000000,0x2000000000000000000010100002082500000055500000000000000) :=
  ck 18 "xxpcaMvFqWHRyuDj2UyZ5TMsNkecVzlKbTlGmHRnw5Zk8qJx5THxjOHTlHcpKV/DZG4puF0Hhzxiy4uUw34yPDZT4WXJpQ28aiW3I/IuOZQ7JWZHjPFqNOMp8U40p6MUvMnlJ15UyZxNHjiw7Nyo0sfjTNKyuMpbC3Jjyo18ZS4qdFo1wbjjUbxY41RfkxOk08OxlRvh0uGMnyM8ZbJXIulnxplVGuR4PMmM8Wck4tsoseV4tIdcjlkbeRlYsc8aaLLsqU8keTXlMyGc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_20 : C (0x5011000000100000000000000000,0x2000000000000000001010100002082500000055500000000000000) :=
  ck 18 "Sw7Glw0m8UeJs5TGyybjLHGxbGmT3JWNinMm8k5ji4xcM7h0cbKXxmThjzkPcaMnhnDpPKNlR+Q8k6cqVWNZT4zKcmWViuxWxjM41cfKWJzZGy4Lykx+MTmNlhmPeMZw5WOZLNHyZVnDmWVHjPwnOYtGPB+GPDmXlUY8mMuO8VjDckm5M+Kk7FLLlR8ZDvKN5B4zxw5Rj402MryaZWM5Kthlxtk+VMc0pxjZrKSnjlOSZs+NKk8mcOrKZxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_21 : C (0x5010000001100000000000000000,0x2000000000000000001010100002083500000055500000000000000) :=
  ck 16 "jq1UTpJkz4sblNQ85Rcq4csk5k3Fk8aY3ymJxXK40wbibkvjMsPB/GoVspp6YyM5w44c+UMcXlymeJbMsaFtnw45mMiuNXGspjZM7GaNNLjnjJZVc5Rmk3HKaxlv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_22 : C (0x5010000000100000000000000000,0x2000000000000000001010100002083500001055500000000000000) :=
  ck 18 "JlLOB5zhy0NmxmlHL4scyHjZPHJhl55HGtKONPDD4XPhysoxj5Q8tTKZvxqK5R5jLjSOxbGZ5JeNDRxuHsmZZ4lzFw7JVxHxWjjD5GqY040Zsf4sOpXMmjbJlkbMpbjS5HjDtC8WsvGknYa4nJMp7kcpyrlLPGU2Mcyy5LFNrLZDZNsxt40xU5MY/KjsWUbZOPKNj4jxyG0qfB4XYNxyVOT8OjqMjk8p3GcjMpyeTKTxnlM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_23 : C (0x405001000000100000000000000000,0x2000000000000000000000000002092500000055500000000000000) :=
  ck 16 "BSycWXGVGcryNRpeLI7KuRvGOkbHLkso8zw5YcnGK25MnGM5THOMtFm8jiceMp+RZbKcpM2PwbhtRpjlzlHRbjGOXMmU5RbKvjJodsYyq8jJ2TLOTMxsY6McPb5MyWxpONLKYvnxG4dFspJ4b4obHhy5S8h5SzsHOHY08ZjUrM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_24 : C (0x405000800000100000000000000000,0x2000000000000000000000000002093500000055500000000000000) :=
  ck 15 "BSxkPw2VJnSeThtwtozS4adLDjlG24ycWtGLMnxpHbyjWYrYOWeG5DxL8LjS5SsaJ43MZL5HMmbKZ8g+K5SZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_25 : C (0x405008000000100000000000000000,0x2000000000000000000000000002093d00000055500000000000000) :=
  ck 17 "BKqLD8pM44c5I2ysZvKWWlMzaNRnjFleHIfFY4qczxlSeN4ZjnFR7caaOTk0myypzjDtxZOTOMmcrkmY3GZG48Y0zo1LH4rMi2J8VnE5WTZHxjSecZlkzOUs5PKqNKmeF0bGN4z4x0jbGxpRjuJfjKxlkbPGD4xnw0zLo5Gw3f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_26 : C (0x405000000000100000000000000000,0x200000000000000000000000000209bd00000055500000000000000) :=
  ck 19 "3JolnJ4x0eMnDWN8mVQ5eM8LifKmSrY3E4zjQ6dwPKjV4pps2HSxwy4fJcU5VlXyHLh4XC2PlQ8oXyaMm8HkeSG0fFLeGxniw2k/yU4zZkxZnJozjLjVYx8oxnlcKsTeV4zSjso5xo4zxh7lVGzDmR8pWk43w5jMZlnlMbHJpHLnFp4w8Y6UZxXGZk/I5G+MxjlMrxTmPJk2TZRnyZSL2BtybeMayS7Idi2VnGOTlORzLHD/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_27 : C (0x5100080400100000000000000000,0x2000000000000000000000000402092500000055500000000000000) :=
  ck 17 "CcxyRtg8aS/EyuNG4zGeKxtGaeE8Yx44ysfDmeLTJmM8rI5R5Rx7yo2Gw3YuDslxWit8aZTLJ5MdGmcZXJnjSY5cmTK8pjPBrnizG8Ki+FcZuUqyaU/EnKM9JksuPJTGflDpcLpTjK3GaNReV5Kkm2cWw5yZpZ4xxO8pORxlmTjyOleHHkyajxbGjbhyxnI4uOUbci2J3FizmUqzJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_28 : C (0x5008080400100000000000000000,0x2000000000000000000000000402192500000055500000000000000) :=
  ck 18 "LRaylZMzkbwuTspkycL4s8hdDc6NcqpaOTCzydiYzPJpeNI8acmY2eMxYz4zMvEyZl4smXlQ55JcfDJk8bKWl5TWSpmVyeMo5NXDxvJo5keTGbMpylZZ5Mw3KXI40txlZOY+UnGcqZPKmOVhvk0jpKs8jv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_29 : C (0x5000080480100000000000000000,0x200000000000000000000000040219a500000055500000000000000) :=
  ck 14 "FHDkbk3I8sWOOSzyi8WmWRrjZHcNljOJzLMlnhxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_30 : C (0x5000081400100000000000000000,0x200000000000000000000000040219a500080055500000000000000) :=
  ck 16 "KxxnFjTHcOOVwyyrCx4z5GsNlXDm4ZzGcYtxpcmPkYvKj8HHLFpLnlGZsaeNMwZ1h7EeJqj5nGWXwZxVbidKZw5VR+LSf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_31 : C (0x5000080400100000000000000000,0x200000000000000000000000040219a501080055500000000000000) :=
  ck 17 "S0jljcqyYvKJ5G2TTxmTMyeUzWJzyljUbicT8aibG2Up4cclOHZPFM7kpwzo+FclsuTRsyNmcfKOYseFw+HJjZcaeUmsbjOMpbSZeUjwuzFyh2Um45FyljxhefGHks8kbSuUzKePE4nkdh+Rpxk5xkyzxlHmU8LHONYzJmly4yrZGfw2OVjYccbKZyTWZ5Mpc4lxaPDOVPiOcZxOONJ8ZYraSbK4zxjRnk5C8m8mZKyM+UbkxXDl8qRuh4csOj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_32 : C (0x10005000040400100000000000000000,0x2000000000000000000000000402092580000055500000000000000) :=
  ck 14 "MZJ8U2M8Y4uMbjxqTDO2McZOXKuTJPRG458mlQ5zkrHylox3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_33 : C (0x10005004000400100000000000000000,0x20000000000000000000000004020925c0000055500000000000000) :=
  ck 15 "VLR0sZi5PKymZKuLRW4zI8eSymXJlcYrleRjscaPFrJMeO8mS4zR4Yx8cnGY4dkZsd4jinjPDOjxY2PlRnGcWXyVHkyyllJycrkcnivlJf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_34 : C (0x10005000200400100000000000000000,0x20000000000000000000000004020965c0000055500000000000000) :=
  ck 19 "SnGcWnKNOU4bM5R1KmxrkzGymWsmY2XhnMycWeVJi5PGzIc8jOj8ozYN2TRmeQ8cmw5NeMzkU8mU6PDZmU4zHcbyjmTD5McynKW4y0k6NyjLleUxnKeGcnGxZYuV8ZlNmNGeLSbFpUtylmxpTbFlOMs5OTXKmQ3G4tnlHGPKZxuUsZlk5jxmmcmeHB8tKN4qnGcbyjYbRXDTjOcxmTmMfjTKmcNLZWxuVIdxpmG8a4mdKxjONnFuMxsqf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_35 : C (0x10005000000400100000000000000000,0x20000000000000000000000004020967c0000055500000000000000) :=
  ck 16 "DMlOXFaPIscl5Tkw6zlHHlTDsY8Jl8x5Bq9OHUcblRrI3KY4bxryYdKxpjx40XGaeMZi+Rk5GXxHHOPFpYx3lHJxmVlHxZY04vJkzZKx8NjOHRa8LLlHGnJkdblSso55UONyqfjMqsk6WTJbDw1lcpZvGLGnixyp4zDZp8yOlYzNDZl/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_36 : C (0x85000000400100000000000000000,0x2000000000000000000000010402092580000055500000000000000) :=
  ck 17 "FQ7KxjZwenDkryZkXjJaKyvI+D3BycNkc5xsjpHeQvSjcjaFrPw1SeLKeLRmcjMe4cynGxWhvKlcaOcYuZJvjDh8vDWMZ0dllTFysmljWeUtMnGLyNmnKZlyTizmMvk0w6XKNxZOxo3FpG5GY9KO5ScbGq8mmTKcx5VQtj4PM40zxllMpnlRdY0beNEbxpS8mmNh4yqfkczErTw448WHZcqLYpw8pPhsV/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_37 : C (0x80005000000400100000000000000000,0x2000000000000000000000010482092580000055500000000000000) :=
  ck 20 "SxmXJlslhdLkPjUpxWY3FM+NQ5k8cZjJuWNlK+SzGkc8aNymZR/KLKU48o3g448ankPKPKwsO4rLh2UbGzyOlOZLMZ8aYyzkq4Y8nhx8JzOTRuE+R02JxnH5NLJnGU8aWLTGZxl+FzB5F8MuxXxaMcM2eLRxbKaXGkyxWXwqyW40rilrGXKG/jRqTPKVpTxqXyjYsa5RaM+LI6zI7lIy4o5/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_38 : C (0x5000000400100000000000000000,0x2000000000000000000000090482092580000055500000000000000) :=
  ck 18 "UcyzKajNYdZVlHYrMWNleMKx/JZUuNQ+TlMWjZG7HGZuJzMU8ckuY8nlyWZMY+M0qnGeRpseHDsXFk3i1Fsk7E6cpxk5PkqrGY3GcsmblMYzjcqTNyWNi8bwj5TliNxjnkmPFUeXKZMm4fyHmYtZHgvDseNG0ZpZxpyitlkccfKmDx/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_39 : C (0x10005000000080100000000000000000,0x2000000000000000000000000402092500400055500000000000000) :=
  ck 19 "JTOxkWTyfGTkuNQ4bZxrG41k08HK2WVcR4l0nlSaNnFjWV5JXKWw6fGoaLw54cS48cmuUrk0dMpOUcnclGzykyj4y1pXKUxnY3xo1iynMcjLuR0ZyZPFuHF5TFaVxynjUcXI/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_40 : C (0x10005000080000100000400000000000,0x2000000000000000000000000402092500480055500000000000000) :=
  ck 11 "BxjcY2lGc8OOOLGdGlvJkyeQ8s8ZjMTx4o7jLKbJnP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_41 : C (0x10005000080000100000000000000000,0x2000000000000000000000000402092500480055500400000000000) :=
  ck 20 "VDTivLKsjPGZUmeUpl40yso8uOMofJWMr5GxxscZLnyVjlVlMw5N4ZyV8ZlqTlymUy5Ky5GdZyWlhtZUOyyK3jDsUfymYzlJnSWyjbjLlTilxXI6M4vlTJnJouNR8ZljWGzxpmGxtlZKOcl4dK3jSqcOLNlc4ZyWXFyR6WXDOxiHldjw5ONO4zGmaNK5PGGbGnGeTG+NJ0pONYdyrI45Rxs/Fko7BseTZMqeTMnE7yozeQuji8qXJeNRxxlzDOWOXjLE8pHlYrJ40XxYsy4z8jWkk2uHDbimclyFueTMbIfGceLJjwsq5xOlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_42 : C (0x10005000000000100000000000000000,0x2000000000000000000000000402092580480055500000000000000) :=
  ck 22 "nKUtxGeU9JSeHk2NY4wzk2T4xyOca5HGOOSzYtZG8qN40codhx8pkPjZXEbuSo2Y3HMONlxTmZjHNyaSzjLM8jOZOjLJnkyrixuGc8kzOZidi0mY5Nnh0mcwz5LLKfGpjUmVx5SpOPG4M8Y5z5RSeRw28YrJ4qXyqTwzljM4sbkcPh0OmXGP40ZNjyjLsHmwzOh0vlTHKqNY5NyRnY5Ubwx4y48aUj4rYmyNkyrxH/DmaTSbkxrHjM5McxyW4lxqXHI5mwucaVeC7DWK4vLD4s0rCtWVMss4bK3I45xTYxuHMnYp3GNpY014wrlaJvB2Tw6M3C4uf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_43 : C (0x85000000010100000000000000000,0x2000000000000000000000010402092500400055500000000000000) :=
  ck 16 "EcrMWZUsnLjRaPyWONZLG5SzDblKeMxVnOSsY1zGmN5SxbJhdyH4sTlxjTfKhrTManlMuMOcfKOTI+HD0eMWzFj40ng4fEq8Fc5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_44 : C (0x2005000000010100000000000000000,0x2000000000000000000000010482092500400055500000000000000) :=
  ck 17 "tJxjSyvGnDktkyeXKGeNMei0mzI2JfORssOMedlGxuTKKdyhw+Tcop/JMzGWwdj6VUsmH8pmWMuUnjGyeUdMqbjNMyjNyZT8VlZU4zhy404ZOOHZLw2PixR8Ov"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_45 : C (0x5000000010100000000000000000,0x2000000000000000000000012482092500400055500000000000000) :=
  ck 20 "CXFkrnJZllyWTNlHyqVWNNDY1sjlh55UrLlLTJljT4vGpTjNWVYdXKi0zGcsyWWyZZ5GyuSp8mONHhnKljeG5ljGOzJ8mMdLDbGN4sdDnjHcWG5k5HiZOTymOpXFWHWMrcY05cpnjRyzRaeMarKxozyZwL4uUfkzJ0bGWVonnKHi1KWybKuNZGXOUvKplOLXJlHjTZLMuUx5PjTUGyuHLmNPDizZcmjD4ceTyh2eMcXTKWOLG2NyZTcaZUc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_46 : C (0x85000000000500000000000000000,0x2000000000000000000000010402092500410055500000000000000) :=
  ck 17 "rNMmNORx3IZxnnKlHrDow2eJ2iTGePjGOmdhpDvG5DOG5vDHhyejDk2eJjw+M5MWY5HcmVli0XxllZXwLsw4dcLWJczlnlUmZOTOcZG+LGPF4bMNjzGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_47 : C (0x5000080000500000000000000000,0x2000000000000000000000010482092500410055500000000000000) :=
  ck 20 "5jyyqpXBti2HHYdWOMccO8qTM4azJuUzKzyhm5NSrGy5TORonyjw48cppOi3jVJlo4zNmTTPJZnGZLnGWmU5VDW0bOOLU/GqYxeI41POHK5HUeVKcbGclk8mLWVxWuSzGOYbk0vKVcjvGR41JWcOmN5MNPJM3Ithx8WTLxirizL4xlsMykv8GcLw7jWLOSmcXC+HC7OMf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_48 : C (0x5000000000500000000000000000,0x2000000000000000000000010482092580410055500000000000000) :=
  ck 17 "SxcZbJD3Jk40bYuJWN1Hixs8Ux5jY0NY5ysvBZ4diw2jXOSsbG8h5WJs5KMZ8aeNJxxkuNKVeMnyOVPizGk/FZWWInnDY8pW5Mp0Y2nkqcuMpyiuK3JyZiTlcx7E1LOXGWWmlLOR1lKLdf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_49 : C (0x400005000000000100000000000000000,0x2000000000000000000000010402092500410455500000000000000) :=
  ck 19 "DUZw2NwzrGlYzOKsxukzEeVOw6Pyi6M4l5GkZ8Zch5WXDaVSuS0yaaXjR2NLGscn4xtGHlblJymNcZk2Zxji2LNPKZHaU8HHhyeR/KWOYpW2LDieGX4TWTXHQc5Lhvw42UpxsaTTeRso4Ox49EfKodoaPKVnOSsy/Fk0sWUcn5S0ycjyTZTjxpHZsqWUuTM0ouynjMseSpx0eUtKcso6N4lXNyDy5xWNizHGlMvGlsa8WLGj2MWcNyjWwu/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_50 : C (0x5000000000100000000000000000,0x2000000000000000000000410402092500410455500000000000000) :=
  ck 21 "B0ZxxOoO2NYzGbZDwvKStxXxo2jMeQ8fFoceKccpeUaVwfivDSZyzo0s4eRzKcjTPKYtjU8ZmTksrUsvEecjKLM9jKbJzCt5VKH4cT2GUfMnPFmHONjSuUp1H5MaPIusOMuU4zyUs6lUY3Mn5GzGZUWcWewtkqyrF5JZTceKsvGmLwbLMlbGTmPGrlJHjzOGy8kXkcaXOLE6eUrPk0zJnTSG2w4y44ZxcUrGvwmxuGyTcmY2Xkzipw6jcmZNh+RLZTMW8mktjKVuMquUmVc8WZR5F0Z5TYt/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed1 : ClosedState 218 (red1, blue1) :=
(br 92 (br 94 s1_0 (br 82 s1_1 s1_2)) (br 94 (br 72 s1_3 (br 82 (br 104 s1_4 (br 128 s1_5 (br 136 s1_6 s1_7))) (br 132 s1_8 (br 142 (br 50 s1_9 (br 38 s1_10 s1_11)) (br 52 s1_12 (br 32 s1_13 (br 162 s1_14 s1_15))))))) (br 100 (br 136 (br 142 s1_16 s1_17) (br 128 s1_18 (br 144 s1_19 (br 96 s1_20 (br 72 s1_21 s1_22))))) (br 118 (br 96 s1_23 (br 95 s1_24 (br 99 s1_25 s1_26))) (br 82 (br 91 (br 104 s1_27 (br 99 s1_28 (br 79 s1_29 (br 84 s1_30 s1_31)))) (br 124 (br 90 s1_32 (br 98 s1_33 (br 93 s1_34 s1_35))) (br 115 s1_36 (br 127 s1_37 s1_38)))) (br 124 (br 79 s1_39 (br 91 (br 46 s1_40 s1_41) s1_42)) (br 76 (br 115 s1_43 (br 121 s1_44 s1_45)) (br 70 (br 115 s1_46 (br 91 s1_47 s1_48)) (br 130 s1_49 s1_50)))))))))

private theorem goal1 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed1 c hn
  · intro x hx hb
    have he := redFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red2 : Nat := 0x5000000004000000000000000000

private theorem redFacts2 : ∀ x : Fin 218, Bit red2 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 74 := by
  dsimp only [Bit]
  decide +kernel

def blue2 : Nat := 0x2000000000000000000000000002082000001555500000000000000

private theorem blueFacts2 : ∀ x : Fin 218, Bit blue2 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_0 : C (0x5000400004008000100000000000,0x2000000000000000000000000002082000001555500000000000000) :=
  ck 15 "Jo2TkbyacPJZOM2DzJl8qUrkceMzYnLFY3JZyWPkcsPGZ4qyvDY1SpsZZyaM2yV4sthrPDmTRmM3JbjDyjXP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_1 : C (0x5010000004008000100000000000,0x2000000000000000000000000002082400001555500000000000000) :=
  ck 16 "ytJifJinQz8aNJeTMZzKlspl4dRaU9GlY4454TsmZWzDZZcWZyrxoWzMamTG+VSOxmc5NHGzkrKqNmNcmjPyTJlo8OnKcaWWH40cpsXGbEb5TGTxyWVlHnyLmSsZR8nhxxo2TOcY5ZNl4yxVjyTmcmTk8mZWKdG+NGTlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_2 : C (0x5000000004008000100000000000,0x2000000000000000000000000002092400001555500000000000000) :=
  ck 18 "1VFprKrFaNmNDuFlyni1LGTPGo8meMzEfKmo8ZZh2VPGLjXJpUY8mPjFPLjUziOcOl8jicuNKZco7hsZXKx+GzHB5NPKZZRls2HPDSlyeLHkyZy4x8mWUuOg5co3iNnMmZx+KmNcxRi7jLOSzK5MtLG8OTM8qY2M4nktHhcVsbitE43w5Gc2U+S0VsZOQ3MrkybK4WfJkeLODnJ5yZh5MuZLMVp/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_3 : C (0x5000010004002000100000000000,0x200000000000000000000000000208200000155d500000000000000) :=
  ck 19 "DScovIs5S2PGWMeJ4zRrMalOTPkmVGnI+Mdxjj400lyWyZnEeNPksdKY08cHix8yo3E6Y0mc8pOU58mZY0eMxeMdRm5G04xbGk3xWU04WycbFS5j5R0cTlxuGnJsO5Izo3JOxqSc/EXlSyj5Kp8OjYzM4myuSxsHHnkybLjGpi3lThLpybBs5xWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_4 : C (0x5000000104002000100000000000,0x200000000000000000000000000208201000155d500000000000000) :=
  ck 14 "BLDsOG8i5D0lnKnyZZNKOyxR5uNGlyxpPJjTWeSzJnxlGeROTp3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_5 : C (0x5000000004002000100000000000,0x200000000000000000000000000208201010155d500000000000000) :=
  ck 20 "Y0s8F5HLlHjMmcZM58apkJvKXYysnyNjRbReLcOMnovBtk0cHj43JM4xyypXLlLKyuSrKTYqorzg6ylcm8ozKuUWnk8VmcU5HNSuSqZy+UackuLxxjVpE+PGyNZZMljXOMyq8lMzhseScyw7itiyslnJk5M8eMzicrG4plR2HwzjPGLxqN8ZWGPLMNuMxslljcZeVUZyw5+UtFk6U0qL8moy5ONJ5VJWxOeKsyvIwtp5HMq5jLG/I0eMccZXGS8h5lSS7xjlOOMbLGsi3krCzk/jSzFpGzcotyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_6 : C (0x5000000004020000100000000000,0x200000000000000000000000000208200000155f500000000000000) :=
  ck 21 "BI1PHIzlZHxmQ85TXGhpyW8jOSxsppsM44fKOnKQs25K4Z0+VCucZ4ypWXGxuRsWc8aSjlnh2Mxsyi8HcObGNMuTlSZvksTcZyHo3KkyyuSl0vGmU0l4yadG4zeGzIzlyjlZU5OOPlHLGnKY0L4zjPDmG4/JlWUVsyrGRvg8lPHJljZXjGzEvJo2lXhZxnlNEeOOT8k0ZnHjSacLGeNT4sWw48xZacVTeNJlxYflScHY5WymNw5ljY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_7 : C (0x5000000004080040100000000000,0x200000000000000000000000000208200000157f500000000000000) :=
  ck 16 "UpxayacHnFHllHbSVOWYTXDqTsNuMZHaK8O8SNuMeizGjpJs4x8mUfGYbYtkZzJvirSMecpNsMVOXOPKUPlHeE5ypyv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_8 : C (0x5000000004080000100000000000,0x200000000000000000000000000208200000157f540000000000000) :=
  ck 21 "DMyNnLKTYXk4y5WTKypqfDLGaXhyjnwrWoXcalxOVmNcMrJZaXYnSxpaeSmnLibR5MbDWB848ZORuNThbMpPyNjZRzMnOGsVnPlFmYx4zOcYcXDN5jw5yjLOJ2TeFwuMeS5TJyqfKmTYzcOSzeHDcPMZk8mxjjmU5MZsaWM/Ji5Yxxk+Msmx84XUqrI2NybyNZNLkdI7GeKlZ5SzLKWZZLMnyTlaw7kxbJyi5ZVjlcpLI2XOFj2TJvJyVWjDbPxo4zZRsNuHNMajwmulH5ST0phx4xc4fI2PkOR8NjcyuMdFsqlnMoyctHlF8pZhnHLkZzF/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_9 : C (0x5000000004000000100000000000,0x20000000000000000000000000020820000015ff500000000000000) :=
  ck 18 "Bxo5HZYrJ8Hh2hvKKxyN5LVPKVOJYnyZhvh1Jj4caZVwuzkxplmTTweUuLPymNOSyZcuUPw6U5SN40JyfJiqkm58ZTlFuXksmTlKy8qjjJvKlJnjGzwtmYbnlLGlykvKyjkrZPi0bKWNZcVjjMc4U1yVHsXjKxfKZlI8WnHljKWx4tGOzxQvD40rk5TJzPjRjyizlZjVyJ5RXDnk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_10 : C (0x5000400004008001000000000000,0x2000000000000000000000000002082000001555500100000000000) :=
  ck 19 "FFqHG2NHNyMtjDmzynDcZUYfGbHjMTcZmUvGWeU8pY2LZWK0bI2yblGnKbHicpzKZyeUs0OxnJi5TVjxo3Fh7FOl5KcnGcaOjcY42PGVjZeMxlMuTw8pmXDjlHx8Y2S2HktMZzkLLnG4xxsWZ4PHKbDcmOL40lnDnEuZfGpMdjOM0uMnjZMXC8Z4rEvJniNxqTlxnKG4sq4z4mnFnLKo1nlKpw6mnHJZ4xypf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_11 : C (0x5000400004000801000000000000,0x200000000000000000000000000208200000155d500100000000000) :=
  ck 21 "8ppsjOPB7Cyw+E8uVYZZLk8Y1zktJsY2eUyjpPI5ycjrHjypjlUeVJspuVMqxsccnFnjKsPFZRvFizcZYaym5JnOykssm5M8ZHOTlfGZWLUmzKOcVjPlGxlnkysbKXhTyuNTRmTYzyk5WY8ZLWjjHM5VnjFZcbEubGpjcjWnEneTRxcoy6cmnFUbnI58jmUYyfDTpXhmTw5R8lia+MblKNxWTyaZ8VpjM5My5VMOrFsjHnlSY8qcmHmHPhR9KN8ZjaRxeRbDjziacsh2eMxnKXHlLMmWxqnLIc42Vg52HT5Ksw/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_12 : C (0x5000400004000001000000000000,0x200000000000000000000000000208200000155dd00100000000000) :=
  ck 19 "E5ymjcLHY048YzyWZykpzlMZcXlJlj8lYayNl4W5IzszlDxlcllXibKcixs7IyuTnjRyU1ZU8qTLnJPxYszkyuNTLG5MlsZxYvhcw8spjw5Y8qYeRbhzk8WmWZMuTyWE9Lk0uHDcvKqlSeHUnOHG+LKOnGZTlUrlcY2cqTjTkxyuMaxc5UPHyVkVjcpxXFmXhyspsqZ5ScfKpZU404yynGeUvg8xTnGZWNMZxl4zyLjKZy5Fsx8RvE4s5JP4xjcWUnPI2M8pUbknk8ouJ5Vhm5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_13 : C (0x5000000404000001000000000000,0x2000000000000000000000000002082400001555500100000000000) :=
  ck 21 "lTY8TnCPKVsuKbGjsbi8jWZG8HKnjHFxR47C4+MtiseSjxymbiND3DpNorylcHY2fGWUWeGp6VNGeLSNzGp5NTNGpnGWOTnJplotwzhzhzirL8OlRmLsybkccqcblMss5MTpHbGKNzljPB42TeUjTmMXyWoy5eMcqZHLxjhx5K4ylcfDYePKWh2MznEvjTIdZVOF8qlUyXo8aKdh7GmJ0W5OUr8HRhs0ZdjG0eHxmjTlXCcPlUPHidOPGL5R1FpqLGbxmlmU3hzGWw3JlZLcky24ycsVnDpLcqTZQ48xyZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_14 : C (0x4005000010004000001000000000000,0x2000000000000000000000000002082400401555500100000000000) :=
  ck 15 "BOco0bjPLDh3GaLM5TTKT5F0juMyalTyeUbFnHyjjMyyydxFM8k03lRxZzkqcm2LRjmizncaMblYsNxOsmZ4pysbLjIef"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_15 : C (0x5000010004000001040000000000,0x2000000000000000000000004002082400401555500100000000000) :=
  ck 16 "CymZyZZnJslaLYcPYqY8qHcTceSbI/Gi0qeJbGrxqZOTGh2VPh2RW0pON4csxllM58h4xyVl5HHGa4pzGeHFuQ6LPJpM8llxOaWZTOU4+MlY8mjWMdylyZXGRn5TRjyjcWyZZWM8alY4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_16 : C (0x5000010004000011000000000000,0x2000000000000000000000004002082400401555500140000000000) :=
  ck 19 "NGcZpMo8NHZVnJp5OjSsbLMfDR8ZWLLHklxiu4nDxnSaWU1OHXg8vGMWx5UPKS5Z4zWUyZxOTxmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_17 : C (0x100000000005000010004000001000000000000,0x2000000000000000000000004002082400401555510140000000000) :=
  ck 17 "FMmysyM45JxvKo5McwvLlFnI2XFrGZ8ONkyblMw2WPkyZcyvKlHK5OSYfKsw+Q5lNOXMi58os2LjTOMOeSc4i8LdMlOLOMsbyo5M+LLDxsM4y8mZjOTLh2G8mKzOUpzw5leDqM8acmOcmZUPlYzZ5TKcY5ivI2Nw2lU4svwuR2TlRWY+Fxbhyox5NyMrh3kWnGw4eeSsYxyvKN40sjxjlZw4zPExzlYnHxOZli05RrG4sxuMzDcmVk58h2NKm4zPFUynK4bjZStK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_18 : C (0x5000010004000001000000000000,0x2000000000000000100000004002082400401555510140000000000) :=
  ck 17 "TUrGsjymVONMbMaU/FOMZzljMa5MTbcR2UljyU8XjMyZzylmNMco3jGY5cqPhk3KcmfJSuWTlhtLlMh8qaeNGylsZoytjeSnMZyNjxTlyZmTlSzxZkdHjYeVK8ZlTeJcbI6cnjKrGxlZYyN8Y5ONM8UxucaTYdyOjThzOSZzwtTkxeHJ8ZZYcnf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_19 : C (0x5000000014000001000000000000,0x2000000000000000000000000002082410401555500100000000000) :=
  ck 20 "CZmS1xqlHjwlmVfCxzGxZHYfLlSZew4yrNKrjozG40Va8LMmHxxeTi0xlmY/GONlWLLxWiw6PEN5Ss8mXLZHMYdFuxmMsmXi0m5S8pOVMbleTIpU3sqWZGnkuNPFjWMLPnjGpdDmbI6Ky5UvxhaeLGyxuM5HLJuMjxxpjYbONl5GlcsrFY5yF5hz5GYy8Y2YdNco1iPxjHuUWNxcHcWmMq4Zc4bHyScWZ4yuUy/EtG4aWNRvFWcrjTGcsM8T4k9Kp3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_20 : C (0x5000000004000001000000000000,0x2000000000000000000000000002082410411555500100000000000) :=
  ck 19 "FMcbGZUpcrYvKkrlYvDjky4qdyWZUjnjIrjeGNuMrGXMWFtPkcsPKZpF4c5DZ8mM8a8WZjWU4zDsuTTGZnJmMbnKpjM2LHOUfjHEtjcaU4vGVlXkyyZxpk8sZjHxmVOTg2WxM7DZX4xqLG5YzDyo8M5fKZUmfKkyuNTPGYnHOLHkstlDxzFM5NjcjuLLJ+LLRmNKfDlk0OOxbi8alWR0mN8qONLkbYZ8LY5jDOq2UOzMcalG3lK0Waw5h4a0eUa+SnDlx+Mcxpcam0paSzG0meJwfPDOHk5Mqc0Zw2o3gr/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_21 : C (0x5100000004020010000000000000,0x2000000000000000000000000002082000001555501100000000000) :=
  ck 14 "BTLKNLlMq8yw4xeMW5S5K2DdylK5ZU2MZPimVxl4mljK9wblNixdlYlxpPPJU5hlONOL40PKuGxyzZP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_22 : C (0x1005000000004020010000000000000,0x2000000000000000000000000002182000001555501100000000000) :=
  ck 17 "WyrHIeKco3h8KzkpysRzuU3JmKxrjJy5Bz4nNK8aVYzZhy2TDsjsuSOzDY25UarMymxljcNZuHGNzci2Jx2TOMseLRw+SqysTTv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_23 : C (0x5000010004020010000000000000,0x2000000000000000000000001002182000001555501100000000000) :=
  ck 16 "VScUmeUblDjx5Uo2PyTlkxw5N4m1HLGOmnlTxo4yeF0xzS4xbKyvFNjHlhuVNHcZjllDsuMdGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_24 : C (0x100005000000004020010000000000000,0x2000000000000000000000001002182010001555501100000000000) :=
  ck 19 "rSsyaTjDtJ8NmHKOdjMfI45jSzw1NkzYqVfJXGLlY2E8ssOUtPkTscGZzZxWl4OwfhRznI5tkxq8kdjSyaXGeSsU3I4e4yx4rDlTyONnwuYbLY5TRnjJseLQqzlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_25 : C (0x5000000004020010000000000000,0x2000000000000000000000101002182010001555501100000000000) :=
  ck 17 "TxsxmcaqPJZclZTk0ZL43JjLGebGHNSmeNNjjJbJpXGcmU43ipYytxjysqlxjZTci2WY5R4tNcaStjmMtjPyYxeTNkssrOSzZUZox5HFvGXJuSdI1k8Opj4szMZZTJN5TLZPlNGObGaw6j4yxxsZypM5MuRyc5MWzk0TeMzJvJlkcuU1jDxPyh6Rs5RzLkL0N4pyW8pTZHM5J+MyykePGmyZnJZwnYzMs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_26 : C (0x5100000004000810000000000000,0x2000000000000000000000000002082000001575501100000000000) :=
  ck 19 "EzGxhtnGlGZxnjZVYmzHyZOUceUZcpljM8pmcnxqUalcmsxlZPlLKeHKrlVNHGK5S4twerDHmM+LHKNj8Y4zhxnHjhsycG4z8lS5ZUnlLLJqZzjSzKZlXMbjcmKuYzjQtx3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_27 : C (0x5000000004000810000100000000,0x2000000000000000000000000002182000001575501100000000000) :=
  ck 17 "LTFdC3FTNZUeYqmdKvI2OStJ4tVJ5KbJPcalONZJxc4tkcZw2Z8ozmWU5ZTM40yzFZY3ioti2XjFw6U+LEznMmizZaVyS47GVjM7yZNhmcysk5nI3k1LHkcyOclf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_28 : C (0x5000010004000810000000000000,0x2000000000000000000000000002182000001575501100100000000) :=
  ck 20 "0rSouo0tFzGcmYs7kabKXGcZlZVcqp4zSmdLky7DNLLKp4cyuVyWMZzlUyjo1kvJ41MyeNGcaVfGZGl5Dssj4WVlpydlXJYpPY04s5MpZjw6TM4zyY2XJk+SzI2yxnKf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_29 : C (0x5000000004000810000000000000,0x2000000000000000000000000002182010001575501100100000000) :=
  ck 20 "DcnGcJ1xqLjONGnyR5LOMa8S5LZNNjxqLjFp0ZW4nDbGXlLRcxMcfjHNyZg8zMZmlcjcuLLSszjM0OlxjnOGcymNwtYr5HItyspMeZXKVmeMxyovJjsLR4PMZ8R4zi+KifDjybI5M5GeXGORp4dHhzIx5/GheHGscY4vlMPjVJxyrGTR8o5xVmLNjR+VFnMaG8HYsdibmMx8Y4zlOJuMY8b5Kw8RnhvKY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_30 : C (0x5100000004002010000000000000,0x2000000000000000000000000002082000001575d01100000000000) :=
  ck 15 "rMM5PKUs4uR8nGYni2YyZ3JjOLpNF5XBtizlJeMuSyaU84cplxo1cONsZfGlpYeRnmM2SzMuUdJvGmZZLY042ScmyJtjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_31 : C (0x1005000000004002010000000000000,0x2000000000000000000000000002182000001575d01100000000000) :=
  ck 16 "BycqMbOE8m48NpMeHFnw05WE50njHLcTE5bFwzjZcSuLHYuyTOTis4XeNSzSxmZxizhuPKlmeNRxXHPFi4rLkmaPGPG4sxnGxeMY5xcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_32 : C (0x5000010004002010000000000000,0x2000000000000000000000001002182000001575d01100000000000) :=
  ck 15 "DycWVhxx4tJqPhcZ48lSehS48m5NHhcsmZ8lh2TjORs4zLLGM47icXHGcxjo/DjZhzSXjTF0ucUc4ysx5Mv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_33 : C (0x100005000000004002010000000000000,0x2000000000000000000000001002182010001575d01100000000000) :=
  ck 20 "SyXGSnymWyTWY2TjSmWeUsj5MqsuLTylh4zch1jw6NlcTiw2Z4cY+QzL4cysrixyxmR8ZaWVWUzyUuM4nMeU8Y3GY54xcmlbHyVixlsW5G40lsYZs48ZFyuM+NRcwzjlyZmVKeMvGMbmeNUnGodlNnhsMO5XxWDeMzKeKycOZyOnK4tFf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_34 : C (0x5000000004002010000000000000,0x2000000000000000000000101002182010001575d01100000000000) :=
  ck 18 "EOccpw2HRyrY08co6ZSOc5wth4tZPKrJksyqnEdlXJxZ5HGZsmOR5yaZoy+HDriZ5GpnMsTnGNmTG1jlRxnxozjHY3I42vDljlS4xyPGmLxqeSyVlx4xjyqG04dlyVTjjnJaZXhbFnjNMpqSc2ZypmjOOTSuUsXiyzxmTNkS5eOTTPJWVjYzuNKjnGh4yuPGSZrLPDqKryNmUxspxxVbxVMnGeWTHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_35 : C (0x5100000004080010000000000000,0x2000000000000000000000000002082000001577d01100000000000) :=
  ck 14 "zNGSbk3GTZjKyZy8KuScnyJydGrmcjYyzPB2OTTKxnF8TisqeRf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_36 : C (0x1005000000004080010000000000000,0x2000000000000000000000000002182000001577d01100000000000) :=
  ck 14 "DMNo3JlMpjws7nJUnGrORyyrcOTLkZ402TWNcmWS5LOTP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_37 : C (0x5000000004080010000000000000,0x2000000000000000000000001002182000001577d01100000000000) :=
  ck 19 "McxM5Tk2UrSs8Wpk8pi45SxsmVzjJxslZw7lRxm8o40qZU2VXJrlG1Mo55LDsao1nGqTY+LSjZyqTylcmXEZ2PIyWuTM41nGqXhtEzlU8NnDjZYuJz8pNLlYT2Uw8ymYflHS6TGNynkpxqjcmGxsrci2HnDlyVmV4zDyNjTjMlVdkbxWTPKTjJnLjeTMaaTOcpZDeHS3DYdHlDzlyMeS2HGTynxY1G40dk0bLKm/KWKV5GbHlKzklxlYy5J8pmVsWZjeFzkXkbGylYzTyVyizjJ4pT5MuR5w0PwsuT4oyXFx8THhG7LxYPKXjw5U4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_38 : C (0x5000000004000010000000000000,0x20000000000000000000000000020820000015f7d01100000000000) :=
  ck 18 "BzJSnjYnPIdkzllZYPMnY0lsspbw45cZZUVjyuNnBym2ZVlg3hnch2VZlUcTlPi1lHKxeGylV4nG0VK8Ww5ZOPk0lcsU4zxjDzjTGxoec40tGl5I3JjPcOlmMeMzF4svJK5S4yVnPGinOWT4rMrJk5U4azzIrjjPDMeU5I+MtLZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_39 : C (0x5000000014000040000000000000,0x2000000000000000000000000002082000001555511100000000000) :=
  ck 20 "TRlk2Mc8qHOsmcOY5OWcsU5lM5Syk+UpclPlSofDsS48ljPiwtZXHF5SxxWyyVZMuMyqNeMmNxm5Rxw7jUnLDOx8i1OSabLJWnlTyONGmcuT5Jw5smw0zOYc4zSP8aZSKynHOHy5ZZR0nLGOLH8WMZbiNh+HUTZUbwsWPbwrjh2TOSNjK7P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_40 : C (0x100000000005000010004000040000000000000,0x2000000000000000000000000002082000011555511100000000000) :=
  ck 19 "RbLCzmVkWfEs2TlY0yo8uRscqvJWS0eFxvGY2UWx4zZHckjnGssq40qxq4xnHFY28Nks5jY0dOVKxdHxpkx5NJyl4tRuNI5WeMyTjjxnKpXyjotLkjxmR3KaTbMZVlN4WMzyHivKllZMzxY47lUyssrJj5UVsPSlZxmksfxk2MpynlWMymc4eQ3GjlZ4ZY3FjyjjK3lMmscxspTlnFotFvlGNinGnlxpmcM4rYx8OTf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_41 : C (0x5000010004000040000000000000,0x2000000000000000100000000002082000011555511100000000000) :=
  ck 18 "wuYuNlMplZT6S2NZKsW3JlYw7k5D4fJmWOR2WGyycpjS41WMp3k0sR6Fc5TcmmNLibkvjTFcjkuTMWvJyuB8cmWTHjk0k5zxpmT4yLHo8ayXKWozWkyPYyp8KluUzORx3JY0Xkq5MqOzxqLKcjeTO8qM5KcON0NeRpk8pZZlPCtmNeVSnEuxxi2XGpieVPKHZlU+SpNisZ40qdGdhszKyW3Ji5S4sbD8lkceTjG3lVGlmlJlXPKOTPDouWJzKNx8qWONGeFmsaTvKh6NNJptODnJyuLRrGZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_42 : C (0x5000000004000040000000000000,0x2000000000000000000000000002082010011555511100000000000) :=
  ck 15 "MmWRso2PDsaXFmNxkeLNjVj5MPGV8ZlYOymysiuNTeHKU4s+NGozhnjiyspPjSr4bJyG5yMysPg7MZeLcpjDGeXxk4yzlKU1yyq/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_43 : C (0x5000000104000000400000000000,0x2000000000000000000000000002082000001555551100000000000) :=
  ck 21 "ycpsxZyOJ2lymXEZxluNYssyeC6NOXHGmVfI2KyHm40qx4nZSNxTjPGconZeRnKrJmXFljictlYZz4pbSbGqWOcjZLnE2kzsqZSqVVleLZyZNLqUWxbjNMfGVjOOY18qMscllyY+KydKrFpM+TDacll8lDcrjWSw2xaSPDn4qNyw1otWMaxs8ylaLjSeNDuM+JsVxyZHkxso/jKaS4sfhJ4O1kk1kn43lDrJyjcjTxp8WMeYnGeUWnJcqktw2hpfJoc4+MnMqONhzxpyS6L41RY+HC8ZpymahuGXMT/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_44 : C (0x5000001004000000400000000000,0x2000000000000000000000000002082000101555551100000000000) :=
  ck 18 "LGTymbFkuVchy4yV4nGsOwuaJl2lPkhvE2NxO8KzY4w2yjlyZ41VGaizcYeVRrKnyTYrG3lHEbjS8VmTPyjUqZNJvBrhvgfGauMY58hzONJZ5HQzJ4zJ8Yplvhdi8k1I22MswraPHjUTZPHDK8mWLh0eNF8MzmWSmW5MvGHkTxi3Glkz4d41JdFjw2F4Y9Yxq/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_45 : C (0x5000010014000000400000000000,0x2000000000000000000000000002082001101555551100000000000) :=
  ck 14 "TsU6K3FWKzh1Ysxci1nyTYuMxnYsmM/FjkuKmXhXHHIuNL8Zh6Ryf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_46 : C (0x5000010004000000400010000000,0x2000000000000000000000000002082001111555551100000000000) :=
  ck 16 "yhsspY5WRzXyYbK2xlZFrHktNIdlk8mMfinHGnJpO4U8a8jkzjJ4zIzclng7OMsyOWcca5DxkXNxWkdlxpWNjLl5MsjslblLJk7KZTyyONh3kxslplMuNyOSdmcpyo5mf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_47 : C (0x5000010004000000400000000000,0x2000000000000000000000000002082001111555551100010000000) :=
  ck 17 "s0OZTyipnOUnyY0L4nMnjLDyanJWeVMnKYx8ZXKYXY0dw2WMrFvJU5TOfKZlpRcsobyWK9jUsW4tRblTMmWbxouNI2XHky41Ko2WNcrjHLDcOlcPJk5HMp/JlLjKbKuVSkbLyTLlypZM2HMnjNyorR5MV0myTh1jXkzKfixycqTHjOXB5My7DmHbGpHh40jn5Uw2YscW4tlFbyqUbisbJeSw6Z2SzxOYWcZ5TlNI75Sw5Yrk0bOMymvDZYaXjGx4zJyW8mJrLkxLc4zMm8VmU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_48 : C (0x5000000004000000400000000000,0x2000000000000000000000000002082011101555551100000000000) :=
  ck 18 "BU1BzknPDZWVwpzjSOyWGc7iyOcpWVjcuMjyHxp8Zix2VKYzyykpT0m5WV4yZw8OM4cc/IuFy4PQ4+Rsk2xY5o+TMZ0k5k8Y8ZTGtxJxsnklsx4OH4WSrPxo2SsZ5UeJPibG+ScNhyvDjlkxxPFl5SdFr5UPMWWHjRbw0eMcZ2MeSVx8jjOSzLg1yxsaeLMY48Ocao1sm8NHlHYzZcNjHYthc15RXGPIvJTxWpWDynjJjyMuPjJlw7Do+NUVjypPyZlmTLOHZDTnFxmnw5YzlZMO6LS8kzjJjynJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_49 : C (0x5000000014000000000000000000,0x2000000000000000000000000002082000001555551500000000000) :=
  ck 18 "HGcpaNRTplzg9MfKGdTlJzLGOLTjPwHy2UozxbicOw+Dpw2WWNyOp8pmMbkyxcbOTixcnE4uHH4VyWycOTLuVMaZHjStjLXwbjWE45cNjWORtkyq8OUfJWLWPjSyZyG8ajjlw6TfCsaXDZi+THB41jM3IeOMbxi0N5L4mPFcZNo1w4zHyYb5VTHGw6jWLxR4zljPDjWLyONjPimLMdzMVZZXGpymZjlyHlhsZ8aLHpR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_50 : C (0x5000010004000000000100000000,0x2000000000000000000000000002082000011555551500000000000) :=
  ck 17 "pymyjWUZ2J3JjHZOU0Z8qlZHHjUvGGPFYtjofiw1mJ+UcpjcrDk5J48ZnyML5RXGylY+LFxWU5TfFhxmeGp4nKNlTHxpcpZMXkyn8MXlRpx4qbkOdi0w3Go5yVo5M+ScOcxnGllONeUlXUZWyS40/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_51 : C (0x5000010004000000000000000000,0x2000000000000000000000000002082000011555551500100000000) :=
  ck 18 "K6ZcRsuOUls4Z0rjHGpw3KU7FaK8pZPJOTmVuGxjkfJTY8Ng5yvE2FdGTeI28ZZHyVktHlThviYmfJTpyZjT5GU8ZbyYuZMuGVnDmzjJxljcY4+MqVhzxNrJmmLM4x4lPJrxaHpllHjGN4dSZbGjYr+ScslzDlaNxmM4jmc2h08lLlWHNlGN2NinMviyKPky8VZlR8OJuLf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_52 : C (0x5000000004000000000000000000,0x2000000000000000000000000002082010011555551500000000000) :=
  ck 14 "E0aZNLylspibYzMeD8qZHR8lk1CucY3haWNHk8plnGmUXK5TNvJizMOHPGh8eHSVZR4XsUeHE1/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed2 : ClosedState 218 (red2, blue2) :=
(br 44 (br 63 (br 94 s2_0 (br 100 s2_1 s2_2)) (br 61 (br 88 s2_3 (br 80 s2_4 s2_5)) (br 65 s2_6 (br 67 (br 54 s2_7 s2_8) s2_9)))) (br 48 (br 94 (br 63 s2_10 (br 59 s2_11 s2_12)) (br 82 s2_13 (br 88 (br 122 s2_14 (br 42 s2_15 (br 52 s2_16 (br 152 s2_17 s2_18)))) (br 76 s2_19 s2_20)))) (br 52 (br 65 (br 104 s2_21 (br 120 s2_22 (br 88 s2_23 (br 128 s2_24 s2_25)))) (br 59 (br 104 s2_26 (br 32 s2_27 (br 88 s2_28 s2_29))) (br 61 (br 104 s2_30 (br 120 s2_31 (br 88 s2_32 (br 128 s2_33 s2_34)))) (br 67 (br 104 s2_35 (br 120 s2_36 s2_37)) s2_38)))) (br 54 (br 76 s2_39 (br 88 (br 152 s2_40 s2_41) s2_42)) (br 46 (br 80 s2_43 (br 84 s2_44 (br 88 (br 76 s2_45 (br 28 s2_46 s2_47)) s2_48))) (br 76 s2_49 (br 88 (br 32 s2_50 s2_51) s2_52)))))))

private theorem goal2 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed2 c hn
  · intro x hx hb
    have he := redFacts2 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts2 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red3 : Nat := 0x5000000040000000000000000000

private theorem redFacts3 : ∀ x : Fin 218, Bit red3 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 78 := by
  dsimp only [Bit]
  decide +kernel

def blue3 : Nat := 0x2000000000000000000000000002082000015555500000000000000

private theorem blueFacts3 : ∀ x : Fin 218, Bit blue3 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_0 : C (0x5000000040200010000000000000,0x2000000000000000000000000002082000015555500000000000000) :=
  ck 24 "0nKOlyZbFaNXGaHkmxjx8qjTlYbcTsYdh0ypeLTKi3HZMaVlZLOLKyxYdY+MbHJk5yeLPI5cLuSpZYzlWPDLsnjGycXGPKfKllYxxuFnJOTZxlLON8ji4cWweLcZlMybPlRk45w2cjM42N5Ji05RXxWY8qjZnlJTjjybDZ8VZaTHDZyZXiM5caOPJ4bSi3CuM8qY4+DnDD5w5bkVzGeIzxnHE5bxGdDPI5xlYfi0xcHcl5RaxVS4VtLyjORsuZXlKmMc4uTG8Yyx4t5Mw5yxU4vxVKZxslMxuXlKcpWuUrMljnKpZXGm2MpyZVTG5cPI6HeMppljSqx4ca8WM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_1 : C (0x5000000040080010000000000000,0x2000000000000000000000000002082000015755500000000000000) :=
  ck 20 "TTJSxzY1xmxlF6NjYrHSHcxbw6NOZRspso1k+JszkpdMrFsPxNlsaSzjOMYbxnGlaY4l0PGfhxNnGZjymVo054aKuHsZPGwWvkclxmcp8YsaYlvixlic8VpjTlyH5GyGXHynDslfKjRnkso5c5UcuDZymMzPI6SzKXjxqVTxWR0cPjL5GynKVyTZS5Mjy3EbOUzi+R0sOcbw4rjWVMeJx5LWSdiZ0rScaTlj4xssmVyR7kxwuWcaNMeM3GNO4LwucqYZzYxfhszFZZVG4nh3FmfB4c6Msjj400i8mo2Mbwc5Yc3FmWPkWwZ2xrC45JuM3jTDbJyYsfJeVSlv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_2 : C (0x5000000040002010000000000000,0x20000000000000000000000000020820000157d5500000000000000) :=
  ck 19 "RwzPMi5ymVZUzJnZVWMqdKmizzkccjWxvKk45Hkzh8mY4sXKZy5TSZeJxyPyNjOOS0sY9lHKbLjNMankl8lpZSaGtPKpZlZVyK7kbGmR48i+VIsvGNxwrYeVlF40vkpxpZks/Etkc4ziTONbKsZuUmY8smnE1lW4dJcJ5lcyWUbjOeMbI8pZZXyM5aTG5MlycZsqbFh1KceUuJWcZ+UnJWcpjZM5eVKtKlrKXGWlnKacqXixpsayZw0uTm4dKck40qXcVlPGWxWNMeWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_3 : C (0x5000000040800010000000000000,0x20000000000000000000000000020820000157d7500000000000000) :=
  ck 17 "EzDZOSnS3I4zUrxmThdPJOWRw8xmci2TlXlMrJnGOizPjTHI5aeJx1hysLzFllYynjPxixs5LLil1JTOlcNjnJoyVs47kcWOPKUeTWTwuZT40ZaHXFZckdiNzjRs48H5RPKVymxmcaKy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_4 : C (0x5000000040008010000000000000,0x2000000000000000000000000002082000015fd7500000000000000) :=
  ck 18 "bFylwzcmM2M3KUuo4tOMy8ZY2LUajeG448jLiZeMo+SzJkZ3SV4yayo2ONjHw5cnGlo1aFnLmUm+RyllXFpxU4vGZjjJxn8Y41Y5EvKylaivKqWR5GdG+MrE5yk8mWLcmVOW4cymK8WNPI3JaWTfGk2MeM0ZrHimKtpNxp4zQ2M5yWmUrkvGUfk0wzjeNLMnGM4uU2fGGycZPkbMVYy4seK1yk4ynH4ycmi4xzPjGWOXKU3B5yuMjHhrllF8pbDY5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_5 : C (0x5000000040000010000000000000,0x2000000000000000000000000002082000015fdf500000000000000) :=
  ck 17 "BNTJyjazGWlmTMeRwz8mlaOHRxlypqxbjS5SyssaWOslrjG0TaNjfE5NZNZMuNOSTquRnLkPcqVGbGxm5JyeVMssaVqsOeUsOscmk8qkr5MxysblScY8lkzllcOWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_6 : C (0x5010000040000040000000000000,0x2000000000000000000000000002082000015555510000000000000) :=
  ck 17 "TI8bKNox5SuLZWNMcZylVlPxMy0ZkyuU8ajeVI2PKTY3Iu4zkpoyyyng49ic+KS7Jw2Z8HGcpylo1jcOiysp4nGs5T4dR5Rm8GzFPjUPYlws6PGMc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_7 : C (0x5000000040000040000000000000,0x2000000000000000000000000002092000015555510000000000000) :=
  ck 20 "E0qM5WNyNZLYZsnjPGZOKkYt8pkbifxao2Ng2m4ymi7kZzJHlypMN7i0yOxY2VmUPSLfGmJtj8WMbYaZWlcVsmcHjibxaZMzGZXFbxWK4yk7xjhsyypZcXl4Q+OPKMXLicc4dFwc5PjNGOylG5WU8OWT4nEdscW8U5LFmmlXHjTL4qVjlWPFk4eHK4sZ0WSd2Rxspkvco2MyzC8N5TZRxjx8TZlT4o2yTjHJ5cLOOSLeMynD2TM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_8 : C (0x5010000040000000000000000000,0x2000000000000000000000000002082000015555550000000000000) :=
  ck 18 "CbKlsM4cm8TJOeJ0nGWktYfJhzieVN8VmTOMc40y5SpWNyuQ6wuHeNTKc0lrJpOGtxo2Z5NKsbEekbeLJVcqmyG1kmblKPMNsabyOQ3ZMxs8pZZcksxenw5NjKWyVo+RslmcjYvD40qOVx4ssVOMxrjLcpyWjMfKNSPjOVnhsLwy4/JjHMuDnKovI5aejGjcZkdw5PKaKc5xk5R5UY41/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_9 : C (0x5000010040020000000000000000,0x2000000000000000000000000002092000015555550000000000000) :=
  ck 15 "DHHIOeLK4Zcm8lmDnh0LK7ibMqNcnhwejzxpZic5FZxjjia+JWSfYlmNxsY2XG8OOWNLlUyNcY8kz4zyqksuVHkdG5HGV0ZmGfmSf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_10 : C (0x5000010040000000000000000000,0x2000000000000000000000000002092000015575550000000000000) :=
  ck 19 "FKo0rPFjjNTcosnrDMw2xnksyc5MsyZZPjKOUzpxHpK4sbjTxp8KPYwecVl5GXGeTSjOo43JjjmzymUczkyeE8Ho+Kc0NpcmY8mLKucqY02Us5Szw2OjMtkzLjSyz8OUxjaNxWOOwdGy5J5w1S5XG4rGmZlPGaplwOs4N54cclk2w5jxmG5Mdyh8J7lRssYzNXLDZLaHLJ41Fd5Q3FmTlXI08qTUy5TTxlY1kW2Mlsa5VcYstGcrlSmy8ZobOM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_11 : C (0x5000000040000000000000000000,0x2000000000000000000000000002092010015555550000000000000) :=
  ck 15 "FHKypkrcmYPwzil8NYdDplk0vxkqp4zE7hsbhypcnDLSuG8i7E40njDcXeMyTxcow+LHk8ZjoscOtxqNmMzlUzicmaM38aYyZeLOMyqLPKaM4suMyxzyTkrKcfhsw2WGcONi/DhnkyxZy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed3 : ClosedState 218 (red3, blue3) :=
(br 52 (br 69 s3_0 (br 67 s3_1 (br 61 s3_2 (br 71 s3_3 (br 63 s3_4 s3_5))))) (br 54 (br 100 s3_6 s3_7) (br 100 s3_8 (br 88 (br 65 s3_9 s3_10) s3_11))))

private theorem goal3 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = false)
    (e78 : c 78 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed3 c hn
  · intro x hx hb
    have he := redFacts3 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts3 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red4 : Nat := 0x5000000100000000000000000000

private theorem redFacts4 : ∀ x : Fin 218, Bit red4 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 80 := by
  dsimp only [Bit]
  decide +kernel

def blue4 : Nat := 0x2000000000000000000000000002082000055555500000000000000

private theorem blueFacts4 : ∀ x : Fin 218, Bit blue4 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 ∨ x.val = 78 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s4_0 : C (0x5010000100000000000000000000,0x2000000000000000000000000002082000055555500000000000000) :=
  ck 20 "BMxsaWQ7xmYzZY5UrOUOcpM5ivY1DeUcVcZjeScxVxjV4tJmNw8njLGXGOTjwm5jcjpNeGydJpisOvJiZ4cq5yTMPSZhz5RsZPZ8RZXlI7kycnOGHnGfJmZk2VJmj2FxcR1OTK1xl5Uyo3KxisfkacaPK5TSY4byaVMbxHlM8ZY4tKceLSq5TG/DGbJriVsbGxONjH5UxkPZLeNGw3ONMqcU4xnPJWYc8jJeU5S0rK8kbONMuU0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s4_1 : C (0x5000010100000000000000000000,0x2000000000000000000000000002092000055555500000000000000) :=
  ck 17 "Mc0VPFlmVHyUy45SeK41NPKmUxqH4sXHJjnKNZy4cWOcmeMZnGuTFsU7Kc8jg7BdeMcmbhx2NDZPg8pTxLweh7JONkyt4OU8kc4/IdS4di0ycqeHS0sTl41UOeUY8Nlg9Yx3DkrJ5Ux+ScZcqVuDkx8jWnFp5Syo040WPxjM3GZjZFbRuSyj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s4_2 : C (0x5000000100000000000000000000,0x2000000000000000000000000002092010055555500000000000000) :=
  ck 19 "EsxrKjxsOocnky2XJjMvFRaOyceIfQ7lUyY8WyqXyqmScsjdEuU5hn5UbDY05xlqNaWMbJ5UvGWNxlkxvlJlXVJmNknOlYzyZJ4cynvGLLJ5iZTTjcTktjPkso9KS2WNJvJleTGylcNyTmMxucuSaRx4NxU+TxqS2Ds0pk8LZS1xmX5FZpYPKcjM40zmTK+TMyM6TmTxvGTkWcxuM4bJV/GlSy5GMtc4wtyNZOPJ4w43Go4y8NuSaNYdlTK08mjaRzUuRvCcuHkcPyk42FsuLVxpR40pVyxkr4ppfiouWG08plw5LDlco/KY5VjjMyl/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed4 : ClosedState 218 (red4, blue4) :=
(br 100 s4_0 (br 88 s4_1 s4_2))

private theorem goal4 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = false)
    (e78 : c 78 = false)
    (e80 : c 80 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed4 c hn
  · intro x hx hb
    have he := redFacts4 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts4 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red5 : Nat := 0x5000000400000000000000000000

private theorem redFacts5 : ∀ x : Fin 218, Bit red5 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 82 := by
  dsimp only [Bit]
  decide +kernel

def blue5 : Nat := 0x2000000000000000000000000002082000155555500000000000000

private theorem blueFacts5 : ∀ x : Fin 218, Bit blue5 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 ∨ x.val = 78 ∨ x.val = 80 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_0 : C (0x5000000400808000000000000000,0x2000000000000000000000000002082000155555500000000000000) :=
  ck 23 "PLFslnI5S5xo4tyXGG40plxrI2WeNFuSvE4442NMZaxbK5GO8YxrjYrGmYz5PGjSscuKzMONK7JTniWVNxqZUb5KYtxypU0nLKmk8bK4di0+LjUWZZXLDpcjvI5k4zllixpzFZuUrJyY6PG5LKnJ41KdHFlxOTlycZ5VSYx4y3yLY1o0eVTHJxKz4w7hxuMXRlOOHZNMWfFjk2SyzMnGtlJznJi2nGZaPksGznKh3xjKyPGxizsHnkcppsmcjOcal5GnDZknOcrw6Fs4co8ZyW4uTGXGUeK7E8Vm5LMpWFs40p4yw3xpotk3JmHhuZNyVWU5OHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_1 : C (0x5000000400800200000000000000,0x200000000000000000000000000208200015555d500000000000000) :=
  ck 18 "KJtk41chq5OHLconPB2clVg3FS7jSy0cjOZPKbypMxeTDs48pjjS41K4ZeLFnKbjOHMllOPGTfKlS4nHKG6NZM5XhbGxyZ4VpcymTl5MmM2zDrDjcON8ppRrGxxnjTKTuLDjpcU48qK+MatDclpyOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_2 : C (0x5000000400800000000000000000,0x200000000000000000000000000208200015555d700000000000000) :=
  ck 19 "dSM8nI7KZlSs5yNR5ZTch5SbxjZTkWcseNLZMcmsm3Izk5MOXjMcyeLMxsLkzlRvGVlcoeR8jGyuTVONMa8pieWSrLmcjlS5OU+UbRrFlXGlZlyWOVOTJsm5HjPEeVkyrORy4ZzxS404zeMq0aMzxsmTw/DWklxy5LjNSnDZcPksqY3GY4y8pjjyZnijLjyNZNyNRm2MuNK2UrXGllSrDM55OXlKyOY2yjLxjmyqRrLLlMuU/GQ55lLG5NHGZTyTmLNOeSw1nJZ4jyzKcaaOVweNMc5LJ3DmG5eSsUXxnYxxHjK9I4lxrcqlWWY1f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_3 : C (0x5000000400202000000000000000,0x2000000000000000000000000002082000155d55500000000000000) :=
  ck 14 "BykvFxpZUbG8YrkvKmji4nyjMqNzkrOTPE2K4s4q0Zll4yNyTcWkvxo5TLGZVx4cqcW5Q7HJmXJWWNWXKnxpMuK0aN2My4OclpTL3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_4 : C (0x5020000400200000000000000000,0x2000000000000000000000000002082000155d57500000000000000) :=
  ck 14 "SXUljOclsZR4zhZVwvkm1MeK1KT1xg8nZYw5rMeUPPJaNjHM5U5TMrh0oc8Th/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_5 : C (0x5000080400200800000000000000,0x20000000000000000000000000020a2000155d57500000000000000) :=
  ck 16 "EzJbMaMxsq7KnKlYsc4cnLcZmbCyp5jVZGyrLjLI6L5UfGU2VHGNMY848k24axnLwtKeHRqYd41LlJ4zJbKmVRvDvGX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_6 : C (0x5000080400200000000000000000,0x20000000000000000000000000020a2000155d57d00000000000000) :=
  ck 19 "BSnMqVxmTY1xOpZxllmS8mPKNHodh3JHTjMuK5MfJOMnlNWM4bUzjSxasWfGYzHh1FbkdkVj8izicxWZcslaeVMbkcYzxl8aTSsmU8cTaHymGzeMl40cK7MaceKZjyodkvGaNylYtmWHMuSZzyNlUuXizJOTw28qU5JyWnlRnMmVPKYnl4nTKTk2DXPKaLPGWZONJbjTPGUuZTeNMsbDLjxjZjfJmMzLLJsTZi7JPKWUzyi5Tky+NSsaRc8ZzkWKdsMuTMqWNLPKePKah/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_7 : C (0x5000000400200000000000000000,0x20000000000000000000000000020a2080155d57500000000000000) :=
  ck 18 "E0HnKsbGxOJy4c5xmTyZZU05HHPDUaeTGTWPizHE24yxcrJjlyvC2WOCrsZY3GG58aTM42MXHLlRZyuMyczG5JcjsWNayo+G0mXGizcaRpyeYs3kspsiziuXKD8pSXZjXxR6Y0aymS8jPFks5k4ti0nJ4mVO2SsxqXyZaSfjRxzLHGpNkbk8xaw0suR8lS5M5Oco5T4cZdI7KWTbGLh4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_8 : C (0x5000000402000000000000000000,0x2000000000000000000000000002082000155f55500000000000000) :=
  ck 18 "HHGZXGKsXjyqcw2YyvGONi0cx8mNlh2WcZTljHlGG3OUXKcZjPKWZS8mM6jSvjMnHKWNLlXjJk8Mp4fFidlcOh3ypllmljkzM4xqVypca5MdKymXGspY48aWNjKczi1lMz5JjaZwuM8ZY5LzJo+SZspyPFWw7yWTjRxrkcYPsU2Vph+TGym4os5cjRui1jWNwZ7BzuUnI8mK4Z8huK4vhZZyKdk5lUrxlZZTxWNqGsx/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_9 : C (0x5000000408000000000000000000,0x2000000000000000000000000002082000157f55500000000000000) :=
  ck 17 "EcjnGNxWLYa3GpjS8ZWTDnIcuXlUTpfKZTONjUbxo2UWeKxzJnGfGo1pMZ2SrJjypnlFyajWT4ysWWxplHjXlJncpjOM40nKcaHcZo1F8aOmS3kzGOxqaymskx+Jsjmi0bl0Uz4nMbGbEbORrOMyylvIfjFcsWcqUH8jZK5MmvxmmVjThw4+TMmcnI4eeVKOXKM6ck1nkrMjOeHSclnKXKZXksnJpcmM5PJjkz4OmHkyvGkznCznB5OY5Tv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_10 : C (0x5000000400000000000000000000,0x200000000000000000000000000208200015ff55500000000000000) :=
  ck 17 "TSZmcZck48NqS0jcpWM+GNySuzweNOLGxLpcuUaybKnGpVPyYqZVLywc5eUVzMa4scxou5VJcsrxpYaU5xbkkXkeU3KcpY0+UnKnFsyljaMrI7jHMM7HjQujNhxnyNeSaxrHymLMOK8qNsWSteTRi9LxOmJyxsotl5Rs2TDOsrlMlpxnLhylzHJm/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed5 : ClosedState 218 (red5, blue5) :=
(br 71 (br 63 s5_0 (br 57 s5_1 s5_2)) (br 69 (br 61 s5_3 (br 101 s5_4 (br 91 (br 59 s5_5 s5_6) s5_7))) (br 73 s5_8 (br 75 s5_9 s5_10))))

private theorem goal5 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = false)
    (e78 : c 78 = false)
    (e80 : c 80 = false)
    (e82 : c 82 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed5 c hn
  · intro x hx hb
    have he := redFacts5 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts5 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red6 : Nat := 0x5000000000000000000000000000

private theorem redFacts6 : ∀ x : Fin 218, Bit red6 x.val → x.val = 108 ∨ x.val = 110 := by
  dsimp only [Bit]
  decide +kernel

def blue6 : Nat := 0x2000000000000000000000000002082000555555500000000000000

private theorem blueFacts6 : ∀ x : Fin 218, Bit blue6 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 ∨ x.val = 78 ∨ x.val = 80 ∨ x.val = 82 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s6_0 : C (0x5000000002002000000000000000,0x2000000000000000000000000002082000555555500000000000000) :=
  ck 18 "Ew5k3KU5cTmky5RsWnPKaTOHGpcyeNNqTKU5V0bMfDkthY+Hk3Gjkm5TSxnGXlJ3DMZy4cTnKF8N5Dcc40ZmcaNv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s6_1 : C (0x5000000002008000000000000000,0x2000000000000000000000000002082000555557500000000000000) :=
  ck 16 "BLGycsmNMXorLZJxvGpTZo2TMc4tNLiZcZycryM2ZUy5KsmnjNHjNKMvJyjy4cx8VZMs5FxtkWcOyzkzGZK448aM2M4tzI2OGyc7yTHlVJOWcro2LMf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s6_2 : C (0x5000000002000000000000000000,0x200000000000000000000000000208200055555f500000000000000) :=
  ck 20 "StGcmZU05HG8cZmcWOZaU0ccmTxuVU1DGzmStclYzOXDXlUtRpWHZRvKWdjTGsTbPI2ZHkq42MpmM+JcZzRrSZGdFbkrZTGzMuMbw6ZGbodeUcsplPKxpVlFxx5ZKy5cOZH4rKNjyqNWPjJyY5cjZOsmZ5Ryli2XI3LyTThsbHSUeXIecpplK5U+QuNaTycZTlY8UeNOHJzjNjHxpVkzNh1jGy5ZcU4zbkxjxHTsLsHknZcZHk+UWbBtjcj5MspyTpkcp8jSeZVlyNk2HGdxS4tlMbOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s6_3 : C (0x5000000000800000000000000000,0x2000000000000000000000000002082000557555500000000000000) :=
  ck 19 "BTJjhOjcnPGmZLLxjjZMZxS+Kwr3GG2NVJmsoY15XDaU8aGceMfknKOT4NsmXJNix/GD2UpofjDmWHjyaTfI45WVHMk4zjM+NRcmcSuozZTPEnpONYtGvB1o/KmFzGcWWZNeFsOWZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s6_4 : C (0x5000000000000000000000000000,0x2000000000000000000000000002082000557d55500000000000000) :=
  ck 19 "JTyh5MbscqVPHFNkzNjF5MnKW4WPJpyYtW5JrMbGRnxNZHlPGNWHi3ibKxjyXksZsZZmTK3DZ8qjJcdLhtMZY2cZqYXLKPTyOZLOSsw/hlcxsjSbhzicuG8WK0ceJyad5NGcyM5MsO2Sy7FRsNcnJ4qVnk5Hw2U2cNOYsyeH8pMnOUyyNc5KNzKLLOR4sjfDmTilY8Z4xsp4cmx8aljHYZx5RrKxaxfkOsFuFxjvMGeKbG8MM+JnHGVxU43icx8qHHmSZxvixOylmRuUysmynixTT5G8ZUObWNcHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed6 : ClosedState 218 (red6, blue6) :=
(br 73 (br 61 s6_0 (br 63 s6_1 s6_2)) (br 71 s6_3 s6_4))

private theorem goal6 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = false)
    (e78 : c 78 = false)
    (e80 : c 80 = false)
    (e82 : c 82 = false)
    : Goal 218 c := by
  by_contra hn
  apply closed6 c hn
  · intro x hx hb
    have he := redFacts6 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts6 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


end P3
private theorem proof3 : OMA.W315P110Partition.H3 := by
  intro c e108 e110 e97 e103 e109 e217 hcase
  rcases hcase with case0 | case1 | case2 | case3 | case4 | case5 | case6
  · rcases case0 with ⟨x56, x58, x60, x62, x64⟩
    exact OMA.W315FirstRed.P3.goal0 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64
  · rcases case1 with ⟨x56, x58, x60, x62, x64, x66, x68⟩
    exact OMA.W315FirstRed.P3.goal1 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68
  · rcases case2 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74⟩
    exact OMA.W315FirstRed.P3.goal2 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74
  · rcases case3 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78⟩
    exact OMA.W315FirstRed.P3.goal3 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76 x78
  · rcases case4 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80⟩
    exact OMA.W315FirstRed.P3.goal4 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76 x78 x80
  · rcases case5 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80, x82⟩
    exact OMA.W315FirstRed.P3.goal5 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76 x78 x80 x82
  · rcases case6 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80, x82⟩
    exact OMA.W315FirstRed.P3.goal6 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76 x78 x80 x82

namespace P4
def red0 : Nat := 0x5000000000040000000000000000

private theorem redFacts0 : ∀ x : Fin 218, Bit red0 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 66 := by
  dsimp only [Bit]
  decide +kernel

def blue0 : Nat := 0x2000000000000000000000000002082000000015500000000000000

private theorem blueFacts0 : ∀ x : Fin 218, Bit blue0 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_0 : C (0x405000000040040000000000000000,0x2000000000000000000000000002082000000015500000000000000) :=
  ck 18 "DUnGZRtympRuNZNiWPLZLTQ1nckY7WEfKsw6laTnhsrSLONNOHPSWxOPxZYybii50q5JymWNPGWVGzw7lTJuNMZqGd8Ojiy6RxLw1nlTHxNol4h5kh3xZGynk0rGt5VJOM5GxjvFjG7GNnFjMsp+HQ2S4fKYzlNPGlD5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_1 : C (0x5010000040040000000000000000,0x2000000000000000000000000402082000000015500000000000000) :=
  ck 17 "KsOcOdEZluHLnGmPDpWMtjYuMdTY0TlOHMqXPJKzh2R3PBeUHjXGlJvlNKWnGplTl8mY1YuDjynhqTLY5wtjnGTZNji0r5GscjkfC1ozcqYmt4szTGNjVYfJjw2V40jZyjfKNiswvLHh4rTEo+FzswyxbGc4+MOHkZXPDNi1jf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_2 : C (0x10005000000040040000000000000000,0x2000000000000000000000000402092000000015500000000000000) :=
  ck 14 "FKNWHcNlDbjTGo8mXcjKc5OMax5LZSsmzSpYnZWG3jI2H8Sy5KaYbI+eY0dGsyZZOVHSfGNKx4zF5yS5f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_3 : C (0x5000000440040000000000000000,0x2000000000000000000000010402092000000015500000000000000) :=
  ck 14 "HKNinMTvDbGRbOTjEz4ahbG8fGHZNDymbGp5HGxPKizk0llvyo42MVzF4ysTxrJnE41eMyspbkbIZ5OcVlWeUcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_4 : C (0x5000000040040000000000000000,0x2000000000000000000000010402092000400015500000000000000) :=
  ck 18 "TMrFplWJzLcMdLPFpZWVVLSWpNPiq5Gxsbyk40L5FONzKimlxwflDcWmn4sPI2VY0eTSXK8i2UtKZ44tHxWU44xNlx5SthfjRMlR/Gk5HHljFvxo2jNEzLynhnDLh1nGZYWlHXJeUsodozPKozLjjeMZzKylk2Nk0r+RxmKuUalzEznkrORjw2vEeZGpcY4s/yU2jLOWOQ12VJsqTbKsNlaNWNcqU0kt3GNorGbZ40lyOlWyhzDjeTLlw24PKyWv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_5 : C (0x10000000005010000100040000000000000000,0x2000000000000000000000000002082000040015500000000000000) :=
  ck 16 "xYePHGUbJ5F40ajzDJ40Zxp3hyyZy8gjZ+SnPFoleC7FluMj5VyYLxTnFjejTM8Y4ysseTJycpjl5RpnGnGPlJsf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_6 : C (0x5010000100040000001000000000,0x2000000000000000010000000002082000040015500000000000000) :=
  ck 21 "BHSsnKG5jSczg8ZcnGazjJxymY3xpqVUljj4PLMLuMsjiNxp8aNws65SnE43I6Mzypxoz8pUk+MnORi2NcWMcNm4xxvKM8Y55FmcjYzO4ymOyM6ywc5VjeMZPKS2PKTis5ScfxTpOSxm5MnKc4nMqY8Vk5MtxS43LwzhzKeHMfGjZRuNSM+TGXDnlMo2cmspo03JZaW5ScmcozeDnFM43IeHHjVf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_7 : C (0x5010000100040000000000000100,0x2000000000000000010000000002082000040015500001000000000) :=
  ck 17 "mcWotJsU+TWcqkuVTONPFpGpyNZ4sTziyY8cyXMU7xpOZGstLMaNmJc3JuLK8aJzOUh5ybOVHjNHgT8k4+MPDYuyYeK+KOxPGZjYfxk4cxpw5jnI4rLxg85N4x0PLFObDcR2jcY02eTM0pyZcZHymjJ+MweyZDeVypS5PinKM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_8 : C (0x40000000000005010000100040000040000000000,0x2000000000000000010000000002082000040015500001000000100) :=
  ck 16 "Kxpyk8k8OjOZUuXGONRzLylLOZMqjzlI+SczYsyZxxmXw6UeOSp4cbJeUyssmcVZuUZWPPDjG4ls41kxaiqzxOfGqZYsxjZTnidMOlXkbDtJuSxsZM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_9 : C (0x40000000000005010000100040000000000000000,0x2000000000000000010000000002082000040015500041000000100) :=
  ck 19 "BzDayZcqi2JydDZuJw+R8hsptYyHOxo9htD4nLxS5Rp5DxZx5Q1Y5ymLOco2LNLsS5j4llxxY7lRyjWS1kzyTLSWelTcmZYzZM5Kcp8mjZKVbOSnK5PyOVkZOXKaeNKbJYXcTluVUh41jPBzmLcTmKs54xsVY48ZZyXFqUsrFp/KNZVmZRrJrlMeUxobcqyWl40yM5w6spqaTGyzk7hxqjKc3Jk6MdjcZmeMcZyxM5Rzsf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_10 : C (0x100000000000000005010000100040000000000000000,0x2000000000000040010000000002082000040015500001000000100) :=
  ck 18 "DKLslmWNMfFLphyyxrwrVjKlTZVxyp8pYyni4yx0YyeTnS4mycU/GMTkOzx0k0zjUzw2jJ4Vsb5TSky8TS3KHxrjQ5Vhh/D0WLPxostCVynht4PDsZNp4NZh2Vya4PGcxjiO8aKcdxf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_11 : C (0x400000000000000000005010000100040000000000000000,0x2000000000100040010000000002082000040015500001000000100) :=
  ck 19 "KWPGHOTcjXGWTmXJOTYyzjLw2jZiY2xnLKTo8TM42eVG0mPLE2Nslk45OUzkz8mJdhy4zLlNOM4bGlxszIu41Jm1KzKmN8HalKY3jNKxleHUTpyxjV8mk5VG40bjFlkcfKNj4jY8Y+MqcOcWmLx8LMbjFxpyM24tHQ8uTNLGNS5XKTjk+VFrE5jRrypUxuVTxh5MtkeSOXeJjK8ZZleTKw8cpspmHKZy2TnGZZlS5Ky5Ma+UmmcqQ3OVKnjLxRs40uWN8jhuE7lKyy4dDuU0ivlGNlY8blOLJjcWcxjlyOyXkHPJymNjymv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_12 : C (0x5010000100040000000000000000,0x2000000400100040010000000002082000040015500001000000100) :=
  ck 16 "FKszCuWyZHmHY8qZk4dGTZ5NFspVlXkcxkcbOxkzk8h428pljC1Z40WjY28M6OS5GeFF8jslVkzlLeTTB8mnKbhyNOfC405VlYcZU8OnGeVNKplU+VGxspodyk2jeNQ9Jw8LzkspxcHv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_13 : C (0x405000000100040000000000000000,0x2000000000000000000000000002092000040015500000000000000) :=
  ck 18 "sHjjHysqMeVUrjG0jnKc5HJyVZyaMq+SZPHKOlfDHixuZGZk5SfpRsrGTbkpPEPsOofyaYzHB3hrSwvkcaGrxVylcmWTDvJLpWHNLyfIulZUlTkrsmTOLThxnG+SmYs9lHGNLpTPJVw4+LLMsshtkxVl8WDytkmZccbyND5xKnOVPxSceTZkdMyqFuTeKYvMOlT4ZLsclOMxzkdZMvk0ZTmPE4uuVEvFsOxlD4ecZPJk42UtHSyp/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_14 : C (0x10005000000110040000000000000000,0x2000000000000000000000000402092000040015500000000000000) :=
  ck 17 "BxsmVxOOYzHw2ZGrlOMWPGPxamZI3kPJsaqR7kzTFppXinKtjRyyspHWVJsfKNi1h3HyKx5MuMZlzGmVjNp3KTlTicf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_15 : C (0x10005000000500040000000000000000,0x2000000000000000000000000402092000050015500000000000000) :=
  ck 19 "DQ2PJyNpDbGblVSeLZGcsXlMnFp8ZmVpMxZcmjlUPyHOZfGSeSseVjlhzKaTxo3k0zMnKrGNObGh5WeNJZMymbyZnFnJhtKx48Y3JmNkbFuN8mjlZM42Scms4nGXJ5RxZjF+U0mbJxZk8WlXlMG5Zykzlk3wtmUmyw+Uk5yspjVwefGOHjYXRsk6M5RuJzXJi4s1yjZ5RqyZTw2NTnGOLkzkxnG8lirizlK0fjMxlXJh4xncLiNs8UZnONHI5nizGZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_16 : C (0x10005000000100040000000000000000,0x2000000000000000000000000402092000450015500000000000000) :=
  ck 17 "SNnJTSnjSsmlcnlySyHeLyZlTjSjyNeG2VyZk4w5smZTi55FscOnGZxZZXhx0YyPOxG7lVFjaUbyibORYvDY3kajycP4ZbKso0ZrGjY24sczPKYsrZyljlHFxuVN8aSsmeUXE9ka4nHKbGYcnk+GdKZw5LxOM4dk3ItYzPhnRmWyWLxY3kxysmcZZyVpGniWcZxwzZZXwydlXw4zg6xObiU2OZNyZ4yirOTdGnkyco0eJzcnjGqNHIcdvBtnDjOkyceR8jMmS8nkqNXORy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_17 : C (0x400005000080100040000000000000000,0x2000000000000000000000010402092000040015500000000000000) :=
  ck 23 "BGwdSrjWLyVjxTi8h8w42U2ypLjbFqTPIzjyFyXk40zDHsoeYy8m5Ss0xpNxWNyqfDYzmYyslZzGO5LDccY8Y7JuMNXKpWlXhx0ovCy7DYrH4yMy8Zca8ZlozkLjyjbKpKflHIxXsNzJpGXeDjzYqNoxzzLh0clmOcWo/IXjjQx47kcYfD5IznKjsv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_18 : C (0x400005000000100040000000000000000,0x2000000000000000000000010402092080040015500000000000000) :=
  ck 19 "yrSxbRKeXHELxZS8jjT4x8UuUOhs2Ky84zcaLYpyXE7KNh2NhzuMso8bJyZjZSnLnGl4pyZuKyyY3JmNJcTjnksbcaWTix0bjMyyVXKmXFYtZZeNJ8oc8VjI+VVl4bC044xsb8VjOMbZUG8jNyjjLPDH5KTmPJyljcaY+Mwj8jYeMy8v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_19 : C (0x5000000110040000000000000000,0x2000000000000000000000410402092000040015500000000000000) :=
  ck 15 "G0qcqYtOVHymXDljh8lNjixsc8qljpJxpWVyZ4XGx5MtE3GU5TkfGZUs8mZHktGflJPw5OSuF6WLFxsuHUpqU8bLitJXKmM8lRzh1j8kqU8kueLIbzD5VRaXKWNspmop2J/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_20 : C (0x5000000100040000000000000000,0x2000000000000000000000410402092000050015500000000000000) :=
  ck 19 "TKbJk2NdGHsaVMuYfIzlaM5MxjZT4tGy0ZpZcTo40i85400VYvGXBtPyVLkrmHJi8p4Y8WM47GXD4zRsTRcu8VknidlD5CxvDcblKZcPLJY5JvjHJTXFG8aKthwu4/EuTGXJnBueTTJcmo5XKY14psk2VYy1jx4rUqjqNsWR6TyWZHM5Stw0PsLipzMaN4ZxnGZ4zRxmVvhdGxjY0l5S5LjSMryPjE9LyOSWeWHM5VKxbJmSzlfKlZkPOTNHeKzSscmUZx4cm2JyzIvk8pKxXkcsuJ0uNSrf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_21 : C (0x5000100400040001000000000000,0x2000000000000000000000000002082000140015500000000000000) :=
  ck 17 "NGjwtsXRWNLxmVK4tcjJj5Q48ljlPjNMZ4zFsLOYqx8jlmOG0qc/Cl2Ok5OUs4yPlJjzJ8WZLjMaeF5SLi8D+KOzDlweND/DLmGi+DbQ8jcYbpXhbOMv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_22 : C (0x5000100400040000000000000000,0x2000000000000000000000000002082000140015501000000000000) :=
  ck 21 "0axi8pLjI/HKkk3lkxm4jjzjM2LJ5ZMVxnlJzGbHGsjaZ5KceUyZsbG8TRqy4dJjdhybGZy4ZsZcmmlox8RuC+cY415Gyyo5w6NiWeR48lYzMynjFsjZHxZZ8VjZOMWmWcjj4nQ7HD/EN5HF5VSljcajkeeTTMjxkeNjZUqs8aOZlWLxlVTmU8aVNlVl5DVi3EZsl8lmJxnjGsW5PDZTmQ3ZStFrOLF+FjcmHcMukY9yTWMsbLjFYrcb5QdcmU2ONksLsvjKmWZPGZjlQ6YzjfKLHxpkeOMq/FWWZTIx6nJPGPkqXI8jkN8K4cnymOTSxZ+DDbJy9LKUod5HR/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_23 : C (0x5000500000040001000000000000,0x2000000000000000000000000002082000540015500000000000000) :=
  ck 20 "BxaMzw8Lk0zixjo3ZTGysjuQzZJ/JlHknjRxmjw7lVKcbixpybDj4zDaxaPMWM6GvJY2HlwdK2hdi+LQy6lTmNw2ZS3E5lY+GXKlyaLht8ozMyWT4xsZjh8h3yTSxj5Sym5GMbso8ZZlJvDlp4cyymXI1GfKYdHON8OaWKeRzjMcZOXkOyY3GlPko3MZuVKxjWxjhsrY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_24 : C (0x5100500000040000000000000000,0x2000000000000000000000000002082000540015501000000000000) :=
  ck 14 "bRjsOiccfJllKZx2WMlcnC3w5MnlZGTyo8qXwx5KyT5GZOXHDW4yllf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_25 : C (0x5000500001040000000000000000,0x2000000000000000000000000002182000540015501000000000000) :=
  ck 17 "JTjPIbZlM44byNGZc5OMfGVZHMceSVcHzxjGyj5ReMXLGXlStRpXJ8mUxZpGy5NPFWNo47Lhy4sNrLMY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_26 : C (0x5000500000040000000000000000,0x2000000000000000000000000002182000541015501000000000000) :=
  ck 19 "DHDbJxR5lWMs8ZUbymkvJaOMcPk5SzKxryo2ylaMzKjyR5HkzPJmk5ZLMnjNymTyTh2LL5K0qzKJs4zPlMpjxaXGOXlE08PIx5O40wdibZg5cvGMzZkxzkbDaxl5MzGc8WmTOVOGeUbHZDcjZ8hxxeUlxuSzTH8GyNxaHZLPk0qdFyOHlPlSaNymhyfI7lMcZYzmLhnGNvGlk5KbKncS6UOymZfkpg8yN5UU2eTxZGjyXKZXlMPKozxm8mVjMuScw/kwulM2JZ3JQ+Ssdkxj8Zjozijc5VDlzxpNk0WNsnkbkXFZTnJkec/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_27 : C (0x5000100000040000000000000000,0x2000000000000000000000000002082400540015500000000000000) :=
  ck 17 "CszDTGeONMuFxmeHFpXHw42VOGxNnFlcxpZjxircOm40bIrWYyl4bDONzwrbyZOZVlGxlzjB3KeNJjyyM8mU4w/GS4suNw42UY8qNuMLk8ZfFZSZzkbB2xeTMb5VRUmuVHF8Voyxrh0l4vJMPOK8ph5ZRyVjj5MXHlKT4zRlXJaN/C5Li0quM0h2yVuVlUk7UpXLRkxeRsj8k5Q8WPi5HCuyTfjDofUk42UzHi8WpUL4xrf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_28 : C (0x1405000000000040000000000000000,0x2000000000000000000000000002082100140015500000000000000) :=
  ck 19 "BKU5nGxmZVjMlk3jRkzlclYXMuN8M4XRpykZ4yeNyjpSbOMuI8mPS8VjWTeKscl5HJWNnyDzD0Q75YllcOix5rE5OSuTKT8jRsriyjn8jOozGxpWOMw/jKY8VjK4hv4k5U8ZY4tPJjZNOD/CWxjmMfhceB8S07CuPyHaTRaNMdPlSywvEnleRxOlhxbw42NXKZUcslaeVVK8mOMy2Ytf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_29 : C (0x11005000000000040000000000000000,0x2000000000000000000000000402082100140015500000000000000) :=
  ck 19 "MpjDbMim+VOHMNpTOJyW+NDjw2PDfGWLYcY2uLDylXCmfGXFoxtPkyWOVmPGOM/GNkbRVmuGXDsqYdjylUx4zuI421GTSnjUtj41SrJjjw4+SyXDiz4rMoW5yZZksr8qlLSpljbjMsWbKmeMxOVSXlnFTxqVRZfhPDsL5Rpxp8htkzZLNlGj5JZxsceDZx4sYd0alOXJmM6Ui2Rvxhxz5MlnGPKZHxjZbB5MstHj4bMWeHLRKTuXJTh5YcblZM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_30 : C (0x1005000400000040000000000000000,0x2000000000000000000000010402082100140015500000000000000) :=
  ck 18 "TJWTyZVnGjjJ4Xw0mxl5LLLyZOZjFjp0peGtPDmjMsmyOWdhyxycaYw+XGTvGU4c5MsOlWZNxWS+GWPKyZTkdicsfk1LI1lsp8NjkNxqOUvKOU8lkpnOUVsueNIuY0nJX4G3SY0bPGWOVUafhsaco2PDpZSsnyji0abh08TmOfDY5ksbiY84wexWSuM0p7JTkOxW5RcvKTYrSz5FLsVnIcccZ408qZUp5GcXxqMcbjLJ4xxsjn8ZMs6MsuKi+MqNYncaxScuThn4yjysZypyjuUlbFOcmnhnIy5lHclOZHylWY7GZJuKzf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_31 : C (0x1005000000000040000000000000000,0x2000000000000000000000010402082500140015500000000000000) :=
  ck 15 "BKjcpFuMbyZrKQ7Gj8lLhj5hrsjY0bkl0ZNjPJK5Mr4PFOchdsT4Y1saRsvJSyeQ3LJvGo6Ubh+ST0ajhXyj8ZLiw7JeDykreGyTKTfIbWJynDcZZRsNz4jsX4w8Jyk54PxhxZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_32 : C (0x4405000000000040000000000000000,0x2000000000000000000000001002082100140015500000000000000) :=
  ck 19 "EzMbFnKaJ3BumNic48ZLHymxpHjHiM7LjJ4csm4crLOJxcZvEXYeHIzXHhsjskW3E5kZ4sO+RsoZ8VlTG5U/KWU4nNhzKeDw8krk1jGxvCsbjkr5D4M7LRo8WXw4uMyrJwzlMm+Uyco0vB25MynFVxjmONZPJY5w6XlGxcNxM5OMZ+DXSmM42PKmHUqqy48Zhlly4sX8YbOQ7MOUxtmN40qlPRjxjkPYvDYTZeLyl4sWlZwzpZMXwtOeHUtGxjsTpjI6/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_33 : C (0x14005000000000040000000000000000,0x2000000000000000000000001402082100140015500000000000000) :=
  ck 17 "Cso2XJlspXFmS5KxaJz4qUvRWK+SsUnaG8aNN4dGcodyR6OMzOLSvI2VYw53w0uLJzLENy+KrYXxiHOeizDlPJqPEslrhxObDuS3I3xjUeTMmY5U+HUzJjZG2TTV4blGxsqapWTU1Gx43KfGhpjxnKw54xcrizKZZMcsuM40fJOHR5K/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_34 : C (0x4005010000000040000000000000000,0x2000000000000000000000011402082100140015500000000000000) :=
  ck 19 "BRY07SmMzOw5HRbiyyaxNY4zypLZMn4mU5xjyrylNQ2VeGO5TIlvjMZ40ZrHKyjizkXyXlNLKsVaJ3yNNjHlQ05sSzh6XGLLjTY+VI3JZZkszrDFuTxY3hyjOceI2MeVR3MZnJuSnQ8NPxWNMnK4q2k0syriyyyxeQ3DpXKyo8mkuQ1nYxbLyMnmVw1HjKd4yyWa3CthsdMhdjDs7knGStynkPFi53"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_35 : C (0x4005000000000040000000000000000,0x2000000000000000000000011402092100140015500000000000000) :=
  ck 18 "9KpxZxYXQ+WRtjJW0o5nxhsOWeUrK4Oxxa4GzxZZXxmMnONkmY3FyZcZmTJnG5yNHmM8aZZJxvlKRtwx4sHfhyow2ecqScXPDlM/GIvHJbhnRpVk9K4WsVS6HeHJHYcPK8RtG2OGTxk+Gwy8Xg3GaZfjSOZFl8Kl2Hkqsqa8jMdliyy5UWY8i3ij3w46KPk5M4sbBhznZTwLc4XMcvKZVlNK5KuLFdican5HKccWVyTK8OaHKWlrJOV8Ojhs0cOfGlWHUqXkxlyZmONyTZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_36 : C (0x40005000000400040000000000000000,0x2000000000000000000000005002082100140015500000000000000) :=
  ck 19 "VNDjincK8mKZyuRnirGyXFbw2o4dhx5OUZzDw3KWU8lyRvjTUmymx5VKsrKXKeHND0ZnJox8pTixlPiscpvxWMeUVcnkcNwnNyNjPw5ZMsNsq4pxjeNJS6NXJLitxk+UnMsrDnDTXKKzl4PIzxHjxk4di40cp/GRyzGeUs4bD0jPB/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_37 : C (0x40005000000000040000000000000000,0x2000000000000000000000005002082100540015500000000000000) :=
  ck 19 "DcqOF8UZTJ4x9QjPjZyiqN4TZS/iclQ48PsvGLaMjDY8V7JF+RlOOVhyyw3nGWSbeUXJjwbkfxNkjGeHyqOXJeUOpyqzxLg8meTEm5GPPE2jHhsYzt4GdyjOMhp9kpxxjj+RouaymZVh1J2SMvQ5vg48yxZLrOKTPKmcOZg8XJjynyLspkccbGLeUbKWXGXGReONafFLpHM5TWHFpxo3lJm3xJzJqTnidKU8llxXh0yWzFnK4dGNHiuTDbKrFbxTOJaPGx43DjLLh2KdOUuLf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_38 : C (0x405001000001040000000000000000,0x2000000000000000000000045002082100140015500000000000000) :=
  ck 17 "BRjdGNMew8Zgd1xlinMcVM5xUfinZGmPHGfDjksuSnFxmG+LMWzxkeVHxOWScxnJ2Rjlyy40pXGNbP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_39 : C (0x405000000001040000000000000000,0x2000000000000000000000045002083100140015500000000000000) :=
  ck 21 "BMnKNlMrOU42GwubDot2KwdyOPixcZlw2K4fJuTYcOjykfKHlZDLjtPkw8w8amZjLH8NHJwl3lNRbGjY03DYzPyheg9FofGo3JM5keV4dJxZi3GTY/DocPKZ5ScnF0LhsvDlH40OiuG8h6wzmWGPPkx0pG5VMcW5PJlaSdZ4xsmY08qypXKLllYzHhtHyk8WTjM+NKxsonY404ss45LTiZxxpx5UyqVY1yfGTlR4aUss8yZT40snPDVhyuUzhXOMtKZLY48pj8TS4zKcTY2zLnweODcY8V4cmeKxXg8mk8xpZ2KrkbMaOS8hj4c/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_40 : C (0x5010000001040000000000000000,0x2000000000000000000000045402082100140015500000000000000) :=
  ck 20 "TtE45OMzw1jaRxnidRpJ8sVi3jRlHyrkU7izMWPMbFZXG8aScuHGNPiPMcouUzw2N4cnI2fGDyuTK0pqTw5PxaOMNxR8ljxjky4tPFMo3jYt5TDVi8WcWNozGp8mWsaUacjpfGpYZzknkyn4zHJkuUeWTOVHJvGTG6YceUVvJo1leTMww7jFvFkye5HSsZY08mZozyNlicpx8qTTktyU5Y0y41H8pmWRtORVrG40ZcHyZF+HRsoy5odlUriccfGjTksXWNH4dSZxZSdyNkL5xTlYeTSrLjTeJqmY42OHxNk/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_41 : C (0x10005000020001040000000000000000,0x2000000000000000000000045402092100140015500000000000000) :=
  ck 21 "dMh2ZXBuxxqVI3G5ZSnRjY3ijHR62UfFlUZp6JynYbS7FmM2MrOS1lVxk2aThtxqoqxzDM2sOM2XD41I8mbBtj4wtpxbyNljkeHGTjnJ5TGxjcY5xlPGZOeInbFuDWw6OVy5UZw3K0qvB5cWOZUmlsk47Gf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_42 : C (0x10005000000001040000000000000000,0x2000000000000000000000045402092120140015500000000000000) :=
  ck 19 "x0LqUvCsXHio3iycxyk2VPg5WylZS4yxnjw5TbKZjsOo8jOWD2U4PKbFzkc4xxL3KOUXkbM4nRpnySziuOKs3w5Yy2Ss0cqZNZnGOWxZl5TI1lymmPDpXlSaVhuGyj8ZkrRdYtPI2LjYspjeVHM41KmWXONPKmNMeOMHyO/Jjo2jLKZyXZRsspeTHGdLJYsY2c4zspXGjNlXkslnKyaKnnKkzjnKLjZPhmNjR8jjMvJjhxuf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_43 : C (0x2005000000001040000000000000000,0x2000000000000000000000055402092100140015500000000000000) :=
  ck 18 "EprKsi2F2KzcZaK4XJ8ZnKKyo8eM1xWHYzHjUmyw47wrY2UZbkypzJeFVjcXIxxuXksxplZOM1xpjcaVPkyRnS4zypS5slos2Yyyvisx0ccphnGx4tFbofDVmTk5cmDzJrG4bFvlUpmKcx5HxjR5JweVccvJVks2WWSslpynI2fIyuTkyeG+C1jPFlypRnxi4crJ4zTjUvJmD4zUZx/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_44 : C (0x10000005000400001040000000000000000,0x2000000000000000000000057402092100140015500000000000000) :=
  ck 18 "HMk6ZYTw8afKZi2NyaKy2YzcaWY40bFjnDnkrLKmPhymXJymhtk3lJnPDZNDsyZ4bMVpxk3FOOV4wy49Irk3ixrMdjNEsyW5S8mOG3KMPlL8pmWUmTzlHOKmcY3DZPGxmLobLlKyw7ylRy5xlLbjRjsVxo2R0bjcYuU8ZnjSbHGWnE45Y43yDziyxXSXisxynlRxpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_45 : C (0x400005000400001040000000000000000,0x2000000000000000000010057402092100140015500000000000000) :=
  ck 18 "RpzFM5OUvGUbjjTOLD8lHjYyc4s5NwblNxZlMZPMm5RuNMZxnjHMypZKfKM2Q7cjnwblTZE+UZTynklxh8auGi8syoxm2HjdI/I40kz5HVlHF4yaWjym3KWZjDcjZxi7ksbKPiyN8qZYynkzhzGHzP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_46 : C (0x80005000400001040000000000000000,0x2000000000000000000010457402092100140015500000000000000) :=
  ck 17 "tKsi8NjlYp08Ry5lhzKyTnLkpXMZ8K0XhzGsnJW4tJj2NTSVjcYr8qaaqHYdGuSyZXHyZLLlHi0sWLzjUOfKY0rjZVGeKPKZv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_47 : C (0x5000400001040000000000000000,0x20000000000000000000104d7402092100140015500000000000000) :=
  ck 19 "B1LMmM8NpG5NyZjG8cpWMzjVKMrya4mbjPGYcdjC3yLJ6FuNQ+MZZTw2smlrxo05K5LMnYdHOE7GN5Klck7Cd8NZlYxxeUZzjThlcrg2XLLinK0XGpNnGZcqZjOVViz40mWZcWHcZxhynNnjLRso7SmOyPIeNk+KzFLOTTjXxpTlHk1KzEs+UaxRvkcbGmXixcNyYecGZ5G0uPiTh2wdjsOU5xrlMmPKpZPJlkpeSsyfKZizyjaTMnv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_48 : C (0x5000000001040000000000000000,0x2000000000000000000000057402092500140015500000000000000) :=
  ck 18 "EcVUexjNPFwuXE8qlUycl4sXMaVOZyWuTHcmVkrG4ovDsKuXyGWxriycqleJbGLeVKcaWMblyZjcmVj4xkXLj8ZjLWUWzZMOZZVZyTOZsF4eeVHDpyqsaNOTF41MXw5G3jLFcWlwmyccYnsqLeUjxON8mi2VJON5JyuMb4pzDtJWpLMcbyVibbDZHWHjnkxws5hzjE7GpNh3xmWMj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_49 : C (0x5100040400040000000000000000,0x2000000000000000000000045002082100141015500000000000000) :=
  ck 14 "ScOOsqZjxh0uMscp45TyUePDjS1mNHxOSxwfE5TeRjxWM7jKWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_50 : C (0x5100020400040000000000000000,0x2000000000000000000000045002082140141015500000000000000) :=
  ck 15 "Ms8snI4zjY2UrLKrKi2U+SsbJspXhnKWGU/GOXyLUnMeTMbJl4qnKVlxlvKZUpseRsWXJmTyZeMbI5yOsrxY6NmSeRyyTl4Z2NGnHlKsf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_51 : C (0x5100400400040000000000000000,0x2000000000000000000000045002082160141015500000000000000) :=
  ck 12 "aybGspjXKVmQ7DpVynjLFnGjsmWHnxo1h4xuLOInx5LGpXDOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_52 : C (0x5100000400040000000000000000,0x2000000000000000000000045002082560141015500000000000000) :=
  ck 20 "JjwuUnsbGYzwbspZLKPlUpjeMYexZHZUz4dQeTxY+MHcV8jOOUN4xuHLHgXJvGNjjw05WLNKy8JcfiqcyXJMeG8NiuKVsZZya8Vi5TJZ8TpMeRx4syanxloypblUnDm40Tk0vlHMO+MxysmYxx5XKWlYzjxalwzo1jYPlTymjOLk5JzPDYazOVOMyo3TjJw28qTjY1iasNsVjPKbk+LLJcVpjlcM4ePFpLknFs43KeUnC1cPJk43KNYnipbLGrjHGLxsWvDpjSyzC3F5VyOoeWPlSPKylmUxuMpeM8mLLjlMrnDNjGzjKc4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_53 : C (0x5100000010040000000000000000,0x2000000000000000000000045002082100541015500000000000000) :=
  ck 17 "MpyPGLRxvKYrQb4crcOSnwXlgfKylblKMaZcTZfkyxZHsjYx5jHRuTGxvDoZTx3lGsWh3I0svw2TGMzGfibGxsjnjUpnGrGHcLMrk403xOUZKycvC5XDOG5T41KLlGx8acSXlS1hdEubiwuxrw2mYzXiylKvI068olPMsZh5HOVyclf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_54 : C (0x5100000000040000000000000000,0x2000000000000000000000045002082100551015500000000000000) :=
  ck 17 "ySdyjWbFYvKWXFNK4njHGY+E5h+MmMaZO/GOMZeWMnUeR0srMmqZuNQzWFzxjYqNcrxajbyTRlR8Wm405TkhfFbC1dih8aLjPJco6jjLJrG5MdL5MVheF/GUyyuFs4sOy5FU8LcjqLFXgfjR+GpPGh2FXcYg7bLFvwOM+Ng5xuMqHwtotyNk8UzmNZRWuKfFGNPkqw54nDb5DPKtI5SnD4ai3GOLG8lj5xpTD2JHcqX4WTJyWeTkpTxmyTx8OU2Tw42UOz4bEzyji3GkdkOrOSrThxzHKnw6Uy2MVrHjRWx2NDjkvKw48ZPxHLJxeM0Pf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_55 : C (0x80005001000000040010000000000000,0x2000000000000000000000045002182100141015500000000000000) :=
  ck 19 "MjjHxxTh0cWNKc5xl40yxsmLU5Zy5Rsjw2WVPGfJSjxeS4sWnFlY8mTw2Z8UOxWcjmeMnLF8kuJW4N4y5DnKqvGVK5TJWXI1PhtjMzKx5RrMf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_56 : C (0x5001000000040010000000000000,0x20000000000000000000000c5002182100141015500000000000000) :=
  ck 17 "BccljNycWYzjYxtimxbjPGmHjRoy8lxq5MnlJjxouXBe40cWwfKYxuM08qUyzpJy8iy2jLJ+FysY2cqPKW8ZUrLGnkZR+ThjzSuSxbxkuUV2UzjYsM8nidKnJ4PMacY5OaHHGtyWUp5co4+MyU5S8ouZLxWmPI2fGqZjkq5E8uTTJPKqLNLlLGWjfjMXGK2Nxw5ktDjw+U2G+McspyxPJNK5LZJVnGZ8jLmNLHjOR8mWaLRz5MxacZLnHDo2SncZZOZM8WU5eUpnHLJU5JjbJ5MsXjwzjWMy8lv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_57 : C (0x5001000010040000000000000000,0x2000000000000000000000045002182100141015510000000000000) :=
  ck 20 "JZyhuNwdsOD2THnKVo05VK4K2xmnJPkypnOKrlMxnLGOWHOMzJ8pY4tyZDO40n5GjlcnJnBuQ84sfyTjjOUcnolxxuHTEzHocvFK4sxjPxiueMxmS2R3ErlyjymM2Dy3yVZlkyVM8ppPlUadjMlxWG2PDjM0sblOGbco5jRj8h4mx4snDZ5TLeHKXHC5Rm3Fh3JhxmXisfJk5LDnlKTfyaWNlRXKVHxaxsY6PlGaMrsVuNTKcyqKXK5XhzR0ZjcaNPGoZ2NHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_58 : C (0x5001000000040000010000000000,0x2000000000000000000000045002182100151015510000000000000) :=
  ck 19 "SXJyOWSnLxGsl8lRqTh3iclxpMs8WnwyNeU0uRmwuPxqOM42VibKOZbi1Sjw1nGbFOYWzMeKyaN4yx3GY5TizxTGZluYysTZ5GzL4zTMpXGWT8paSceZMcmpypNPKOlilzyNk5M+K0VYzjNNjPI1kbYbk4sfkzHHGZxjYvKYvDkxtw4ZXZTkZmNxvlGjcg+WTci2Urf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_59 : C (0x5001000000040000000000000000,0x2000000000000000000000045002182100151015510010000000000) :=
  ck 19 "BObGsalcWLZUnyaK0W5R5LMHl4cjnS8poseNZY40ymXkrZU0pjLnw6LZLlLjMPhynB4Z44tM+SsljNxnE2B3ivIuHH8aNOMVlnI2MqcZPPI6OZ5Q5yZSeM8ksbLi3GDY9LjfIeM5FcYseQ5rKnJrkccbl5SZONxVnE2MuMzl8lLkk7i1Lh4sZOxSV7KZg8+NKsK5LGrkq+VC6w2B5/JHFpody4apUt0V5TLDmKy5Gzh8YxbLLjSuTw5mXGh40xS41zkxnyjHkXTG5TGck/FpGzOVOKz40NsZw0suNlxTJHni0ceNKnPDZck5lRs5Rzf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_60 : C (0x100005000000400040001000000000000,0x2000000000000000000000045002183100141015500000000000000) :=
  ck 19 "DJHyVcWUyuMsqVxrkbyWPGU4cbxHlLhxs4zDsfDk5S4Y84WyVjTXHwnorLllMHxmTcYxnis0Ph8jWcpmiac5DdKU8njT5Jozso5VMPjMx3GODdyOOMafjJM5TxpWTk8ZpkybjfFmQ+HjMVkmz4yOeDx0Ly4symo08lhy8lJw2m58ktjFnk5LORnI5Ocj40OWR4fGcqoxzlNjLLK4Lp4y8TK53"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_61 : C (0x100005000000000040001000000000000,0x2000000000000000000000045002183100541015500000000000000) :=
  ck 19 "LGMcpylMvkxtkZRx/KOSs5PGkypXhzHFOeR2HGNOPkpwbl8ZjG4Xh0aNyZyl4mTjMvGcYznGNkbOPE0vlDytKkx0ucmK5FXKuTGcfkw2NZKl0qnyajHlMuUxqZceG1GHnPDjHh1GspPitONJ5KnDcqpxslmN8qkzLlOORtJ8plRyc+VC7IZ4yuK0yZsbKfKVZOhzkyxnk8VmUp2TGc5SzxRsprG5RL8qHWKXH8HFWhuHZUrxo4+MNlPhkc2xuUsZwY+Lhj/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_62 : C (0x100000000005000000400040001000000000000,0x2000000000000000000000145002183100141015500000000000000) :=
  ck 21 "NNKsplbMWVo2UXccmOMsxj4zi5RyWzJjWfGUrkleVI2bHkzE24xlnKCjd2Nxl5MsuDwzisr0pHlkauVUuUs/JobDalXDMe5Q2ZyyY2VMlnL8pYcuKdGj4xU5lxY/KUjseTmVGczlky5GauUZzDcZcaWyZrJmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_63 : C (0x100000000005000400000040001000000000000,0x2000000000000000000000145002183100541015500000000000000) :=
  ck 18 "FKNxo2csk5Jrlxi4Z5GbTJZuMsc8OY4mxWTsZjH40K3DlPDTvGHplZKVuRjlU3Kcnh04zIuypxsmHYclvKLlPGi5Z8pZlNZSdOUpeMsmjeTMTbLKZZxpYtG8Y5MuTWSst4bGylyZbKYrTnjTNKWVyrJlsZTnKhtjWXGeUo0N55TFjZXMKeNmW8OFzlTjOGkzxseLYw8mxuHJtD2UmRszlUbjcmS5XGTTkzxONg3Ro2yp8ZpNk+TD0HjxaOPJhp/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_64 : C (0x100000000005000000000040001000000000000,0x2000000000000000000000145002183500541015500000000000000) :=
  ck 17 "IzjHkpthxh42SfGVjUzkzPKWONMo+UvDHYxtGfwXjY2JyHZWch+UcqcyqZNyplPyORs5GsPiyxqWRd5KlU5fBi+Rpbko3KXDzGMTsXi+HGxofKaV5RjbHBtJj8NxHMZnf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_65 : C (0x10000005000000400040001000000000000,0x2000000000000000100000145002183100141015500000000000000) :=
  ck 19 "Es0jYc8mODuMqWfI5ZljUtxDc4zkyx8lWWZRoteGY2aTyZLxl4OcPylR4PHOLlLRsjnZFqmVPKM5xVlnKuFcnCzyYnSsrsahn8pS5G5JxzjTTLHiU9g4vDlPDNi8yHlZS4uTcvDYy5JyuUWWxnisaw5snI5mR4sZy5eGxxnGcNspWXJVmS8ZuLGcVlfJOTRWeJZyNit4yZm2TKPFmMrnFjY7Faf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_66 : C (0x10000005000000000040001000000000000,0x2000000000000000100000145002183100541015500000000000000) :=
  ck 20 "DULHxMzjRvKGyjOZTy6UxsWbGbI+I9SpZV5FmhtLyaNZyNvDppUspnC6Olxo42VkzleMbklHbJhac54rRsnJTHyPg8pyU5Y08U5bGpZS48YrLjxZRvGHjJxnH8aRZcnjLjRmT1jKxNnGmyWUc4vFLLF40c8paTI3MrjKyU44+VSzjMpWfkcqlyyNkX4XGcY3GY3KMxnl8NJuMyWUtw2J2VRmOOyfJU5o0quTHDncYsZsa5MrhrPgPshhfRNm42LHPGpOeNJxmcWcNh4XOUx3Iy4y4vGY08rxpLZjRmcrhGzzkTDmN4yvlDmXJY8f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_67 : C (0x1000000005000000000040001000000000000,0x2000000000000000100010145002183100141015500000000000000) :=
  ck 20 "NMPKWTKdJjZL9GK0xZWeGw20OVOw5S2Nid8RsaT4ljcZLcZXxh42UWZcsZ5RmVU1cmVZmNyZM42XkxcZxpOso+HDxY2UuZYssa8mlhcdyqMtkzZMcmeSzGeSxyMuL8itGyrlNjwjdKNx5LYxbKbOVeRsyG1sNycakysanjcOWMbjHMqZnjcZlYqsZZ4bE7HFuMcVsO8kzHjUc/GmhyeMnjK5MnG4xyOkzyaZxbJOHY+LFylnDnCtlLOG3GTjZkzPIzJuNWUnMZcZmxSz+MzTIrpONJbwdbDYyriq8aY4y5ONJuUZ3GHjWyUtnCnY2Dzj4Y8Vi8LlxZho9ylqHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_68 : C (0x5000000000040001000000000000,0x2000000000000000101010145002183100141015500000000000000) :=
  ck 21 "Nw1jLJw64s5ZSpmlTRzxNsW5TxlplUN4zFlM+SqM54xjmZM8YdcrjVI2Y4dkls5Sl/JLNUo8R43IXclktjHjHGfg5ToW3G3IPDyOjeMyy2NOVHIfKljPGJ6Mx8qYbi5Lxlkm5Rz8WYeSzGY+RsmTkrGznGaypW5FnGqLcWLJ8Ydj4HkfDYN8R2UcfkaZHGi/E5O4OM7Gi6VNHlGs8mTGfKmLlU40/GGy5G0XkbZUyPSsHN8ThuHlUPORsi8TPlMllmWMmfByz5GTw5w2ci045Sw+VKXk0c8aNjHOND8meNKjyybGnKNisuG7KHo+NRrKOjSsfI1SuxZylppYL/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_69 : C (0x100005000000000040000010000000000,0x2000000000000000000000045002183100141015501000000000000) :=
  ck 19 "Y8PCm8WJ2DjnLKo0ufIN5D8NWMjK5o8qNi1k/DM2ZLLE7ZMmM2H5Y0tGmXKHYZy58OMrLlU4sY3wbUOcWk+UmkdyY6OZJbG8S4zjPIsryZR5Vxi2SXFw6flI2zFaTw1rkZo8coxuKybjVxZsLkz8aTMp5MNT4ots5GzKzkxcjpsU3Rh5k5UjWPJl8KcfjFlVymNynKjU5TYXcOOWLw7xUZzKcmWZJrcZlWHch4dpNuJrKLlk3CpeKtylTl4PKlkk+Uy4w/B7lKdSS/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_70 : C (0x10000005000000000040000010000000000,0x2000000000000000000000145002183100141015501000000000000) :=
  ck 17 "I2ysaLwuTYO07C2G6U4yc3FkmxqeLHwzM4bGuU0pZ4p0M8WTmMy5PizKymnE2PDpnJwc6YzMdh/CY48ZPMaNjY+UmccWcxlTyZZZLxjaQ3iPk0Zyj+VGky5YyPYzyWOkzjLOWGdyYc5Qu5Q2i3uLHRYxc5U58mh2VlS4sypxZY3FuHK5Fxcjcww84+SxmNLnB8sONZbGOU5V4OyZZ0TmZXYOTidjVF8G2OHyi2XjGxsOcqcmNyjk4VnQ/FamUzyVZHMZ4yPG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_71 : C (0x10000000000005000000000140000010000000000,0x2000000000000000000010145002183100141015501000000000000) :=
  ck 16 "xxaMzi4PLhzHKZyPjS0Twzoz8WlpWSNPJOOxWU+LSZPcYbK6HxpTOVSeVLjI5eMlxjh3Doz8ZSTeTGpNjSo/JZmG8lOR5G/KSM5c4p5KuG03"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_72 : C (0x10000000000005000000010040000010000000000,0x2000000000000000000010145002183100141115501000000000000) :=
  ck 16 "tMw5Nxo1yheJycaU5w2U43jGnDZSfhxjfJmVinKnI2XDnhzYxnyTi2G2PDpYOzEz4s8alh41jhjyVw8jis4zlXDmTJbkfk3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_73 : C (0x10000000000005000000000040000010000000000,0x2000000000000000000010145002183100151115501000000000000) :=
  ck 19 "MxnIyc8aNOG4yw8l6HLD4dGo8pxakbzGnJkeL8mLlJuTKXkHlyWNxpfGZmU5SbZTGjPiqXGXjDxsyWaXyaOTZZQuXKRtsmmOVPhtD0mim8ZTZxqUbK+VUoscvKPDmG+RrLGcbKfIp2HK5Y0WxnjQ5sm4VjjSeyuVLGyVWNzJvDOWUy5Mw+Q5XOKy5LRxjaR+MxzKlyOMybxjsmZGeMnjNRn5LHKZyY43DrGY2J+TGTcNSfI4sfkZjnGnRNbJMbLjUbkzHPFqHZU2M8ZmHh4cZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_74 : C (0x100000000005000000010040000010000000000,0x2000000000000010000010145002183100141015501000000000000) :=
  ck 16 "cqUOS/DRvI2UxZM8Y5sLjvI5Hk2U2HWKdKOXxC8WaVcNqUzY+Mh8uZUo8mysZyXIzmUuS3xlknSPh0ZTnHlMmxZcjibw+Up2URsvKovDZOLJ5yHRnlLivEy5jJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_75 : C (0x100000000005000000000040000010000000000,0x2000000000000010000010145002183100151015501000000000000) :=
  ck 17 "MY48yrFpLi8mY1lHKZ5SZybcaZSc5Y1xlh2RjxuUxqLw2U/I5kTjcZnyWTjOScli8qmTPKyOON40bHGdlDNZw4dnLxmVY0bHOMnMpYvkyK+RjhXyo2T5KxZphs2MbwbHmLlLQ3wzlHlUeNKcnL4splXGR1jS3FmLDvxWi5UyPD4xjcTZ4bSxjcl5G2SylXGNnk0Nh7I3JY0byXKYXG5HE+Mz4zFnE40PyVTmYZzh0bKZW8mjHHZRnylTKnicbY+NGxjNlXJZyi2Wf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_76 : C (0x5000000000140000010000000000,0x2000000000000010100010145002183100141015501000000000000) :=
  ck 17 "DMw5YxvGU5Vxk2Ucj5SuxUXbGWUc5yZZJp5TOLxlZQ5WcTZxWNbjMXyGXFtSVi5J8VjxmZ5Uci1yrlK8NR6yljFnlUeIzKT8ZolyfjLKnLMuUrDv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_77 : C (0x5000000000040000010000000000,0x2000000000000010100010145002183100141115501000000000000) :=
  ck 18 "EOY2xjkbw6pslk2TMcoXlyU+UxuFdDh/JLOFxWPKXhcmmjxXxqpS5KXHi0yZ2Q5mNdkyhrLw58HUnjLjUseGYucmV4PKZY+TGnHyOmTS4lbGXlTiOUx7KWF3kdQtHi8ZH2NTDmOPDaR4rHL8h5jMbjRyspnI+HibDxTlJx3jI8YtnDZY3EzyZhnNjM5KzjSmcsZk35JrKxmMycnhvkXSjsjkew2VyTaNZS08NaNWVG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_78 : C (0x10000005000000010040000000100000000,0x2000000000000000000000045002183100141015501010000000000) :=
  ck 17 "KxrHKOPGYL42SseUy8mHJ5GyPhxtwTtlJcYz4srHxLmGtizLKWY8xpkzjXGJ5D8ZjPhsbFljcWJ1ijbcmG4zcZvFaVRw+NG4ayonY3iN4zLGwufEeGXFZ4aNcy8pMjx4Y8S7J5P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_79 : C (0x100005000000010040000000100000000,0x2000000000000000000010045002183100141015501010000000000) :=
  ck 15 "IzjkczxZR5K4OY08rxjWHLKbJca8HYxuQ6ZcuMcPyaZk1kLxj4VlcY8kfGjY4zeVRqMvCbY/FaMxxuMlPZMyZeRjNyZHxmLHjH4ymPJcUeU5ZFzPA5eFyeTFnxpS+UcOyGyVyfFji1jJ4bRsqZ5TNPylMZzizHhrJXFXGxf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_80 : C (0x5000000010040000000100000000,0x2000000000000000000010145002183100141015501010000000000) :=
  ck 19 "QtynDlyOZyZHxJ1jQzk8HlZWXGeGcsWw/GMpo+HHQ2fGOZhx6OMsM7D8HpQ43DizkxbRuRxW8jjZOHGflGcrKMxl9yqS5YuRnFxTxZ4zRY8yY40y5PiwzlyizlyyjJuWRys/JLk4TceFYucnHJTxU6XFhdjxjjPDOGuLYdPlLKZPGZTThs4ayWfww3mSw48WC92MxxTysjk2KPDnyNi2HGc8ZLTUrk0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_81 : C (0x100005000000000040010000100000000,0x2000000000000000000000045002183100151015501010000000000) :=
  ck 19 "BSovI0x5lYmjx5GZyXI2fKjk4tcYlbjjizLGxqU3kYzWLPGcVmyRuNHlyS6SbH4cxsmlHnKTlR5jcjaU+JYWw58amMjwvyj5Dk3cLjHOLi1iTsVl2TJw7KclZUyzmTFvksnGOY3Jv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_82 : C (0x10000005000000000040010000100000000,0x2000000000000000000000145002183100151015501010000000000) :=
  ck 18 "pfBs4yxbFi5htOco1Hw3g1k7yaZHKZ5MllWL4ycbGWcZcmVybxmHOUNmzLiY8yZOTspHlTyS5vDHg+OVZQ7lRsxi5w/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_83 : C (0x5000000000040010000100000000,0x2000000000000000000010145002183100151015501010000000000) :=
  ck 19 "TpYZx4zcSdIyyrD9lVMqvFpHUuSzGxPyphyeRZT4cycPHklOXkcymWmUzJnR8WZZkbLOcWS4ynHnFG2MbYtNvKOYzHEuj5RsZLyzkcStsrJkzxcqk3JZvKS4tkzlGs4dYxslsaJcvE6ZG2HlPJY0fkbKjPlHFnJsk43DLhysfJWI14zcY1i1Ninixk8uTLF0krObjFyy4rLcG5mJjyw2PilxxjzjD3guwzi5XDmSuNjUfKmTJ5lMyPyMNsbkzlM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_84 : C (0x5000000000140000000100000000,0x2000000000000000000000045002183100151015511010000000000) :=
  ck 15 "LUTLGbYtM8Voy4axuLDTuJkrfJGY8eSzDbFk85MwrYbch8h5O8mY2Mph8qWOTLyeNUM4vFsaVHlUPky0ZyN8k4dL8Vk4cjxrjIviyyw54xTeLKSt5RjsYzymUXjKkfjUaPLxYxo3jGPMp/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_85 : C (0x5000000000040000000100000000,0x2000000000000000000000045002183100151115511010000000000) :=
  ck 17 "cbSorjY3Fh5Ti8ZYOyyxbjHGjkvGWayj5TMZpM3Foyy45XDOM5cY1h/JlZk5NFVx0rOGcY/GE7KU3HkcyliuktxXksqXjMHpcWOR8pGy5HHxGPkdlUj3kaymM8pozM5RpjPCxvixqXFvySWcqPh4cZnGNJy5PJk5VOllVeKcWYvIdOMcN8kaZ4fjDtGhtxmNwzLYw5M7jJnf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_86 : C (0x100005000000010040000000000000100,0x2000000000000000000000045002183100141015501010100000000) :=
  ck 16 "nMVOcmM5hdicNyZsZOPjHJpzJyo7jSzGjWVxpk1ZfKM4lzizJjOS8Y5UbHj40rkyrJOVymTjNGeJXGNxnyK6RrfJlTjSxXlQ05Y3GN5JXJnxkrmYyVyjnHMmWxWPkpM4nZxqR2MbylO8NMbjFkef"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_87 : C (0x100005000000000040000000000000100,0x2000000000000000000000045002183100151015501010100000000) :=
  ck 19 "VDmHxjZYt0lY2Thzxkricyq5RqVLeBs8OUxvkzHGpK+NJycZFnjZXGZksszlY0cbyWMslPizLMpX8lZmJtJTTLjRXPjTJw2HObGZLjTjcOOF6UfhmjlSp45JcmOXyWxheHVHhj4x+UbI3I48aOTlS41TKcpuMxnPJRukzlhs2UeNS3I2OVKZ4yycpp4yZyZyWXGk4/B5jTZHGPkmdFfFmLGZzLkOzZWQ8pY8Zi74yxnDxnJmjxK6VkzlRtyaOR0njYsjnGm8mZNkXlSVjx/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_88 : C (0x100005000000000040000000000000000,0x2000000000000000000000045002183100141015501010100000100) :=
  ck 21 "DbGXQnOcY8HkdMpblTKcU8yU8UqeMbk+KWkeLLcWi8MuLOXJLlY8lZSlcZrh3I55HGrJM5RsY/yJxlkPKfiyOM8pYZz4OjxeLHJsxH4xo0mspcjeY0vKNUzGy4acTuRz5FyOLGVwbmyZfKko35EzjlcGcpp40y5F8ppaK8qjJ4tWM+TC6xosd8jaRyyM5jWDnJnyONeHKbjI6THkNfKY45ylY5Q1czicqxvymlLlJZSzw+F4yw7KYcnmM5Uj+DxrYmF8pLOpjJsxxpPlMrcI5eNxidHH4smY6ZS3KYOXG8o0uPDk5G/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_89 : C (0x5000000000040000000000000000,0x2000000000000000000000145002183100141015501010100000000) :=
  ck 19 "BMynFxlspmM6ZUtPJJ5J4cx7FZKxcyp4djDj8jlZOYPyTGcrMPhWNYeVM4psy8plxix45J8qWDsyj+TMw7Jk3DlMli7YcdnDlso+MsZGyuNOR8TPKY+TLKnRoxZzJrhy/C2GdY05lSco4eVRvlCyeWMjy8NmPiyHHwcyyOy5GyLfJky5WD2GyaN/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed0 : ClosedState 218 (red0, blue0) :=
(br 78 (br 118 s0_0 (br 100 s0_1 (br 124 s0_2 (br 82 s0_3 s0_4)))) (br 80 (br 100 (br 148 s0_5 (br 36 s0_6 (br 8 s0_7 (br 162 (br 42 s0_8 s0_9) (br 176 s0_10 (br 190 s0_11 s0_12)))))) (br 118 s0_13 (br 124 (br 76 s0_14 (br 82 s0_15 s0_16)) (br 130 (br 91 s0_17 s0_18) (br 76 s0_19 s0_20))))) (br 92 (br 82 (br 48 s0_21 s0_22) (br 94 (br 48 s0_23 (br 104 s0_24 (br 72 s0_25 s0_26))) s0_27)) (br 120 (br 118 s0_28 (br 124 s0_29 (br 94 s0_30 s0_31))) (br 122 (br 118 s0_32 (br 124 s0_33 (br 100 s0_34 s0_35))) (br 126 (br 82 s0_36 s0_37) (br 72 (br 118 (br 96 s0_38 s0_39) (br 100 s0_40 (br 124 (br 89 s0_41 s0_42) (br 121 s0_43 (br 94 (br 136 s0_44 (br 130 s0_45 (br 127 s0_46 s0_47))) s0_48))))) (br 104 (br 82 (br 90 s0_49 (br 89 s0_50 (br 94 s0_51 s0_52))) (br 76 s0_53 s0_54)) (br 96 (br 52 (br 127 s0_55 s0_56) (br 76 s0_57 (br 40 s0_58 s0_59))) (br 48 (br 128 (br 82 s0_60 s0_61) (br 152 (br 82 s0_62 (br 94 s0_63 s0_64)) (br 136 (br 82 s0_65 s0_66) (br 144 s0_67 s0_68)))) (br 40 (br 128 s0_69 (br 136 s0_70 (br 160 (br 68 s0_71 (br 76 s0_72 s0_73)) (br 152 (br 76 s0_74 s0_75) (br 68 s0_76 s0_77))))) (br 32 (br 76 (br 136 s0_78 (br 128 s0_79 s0_80)) (br 52 (br 128 s0_81 (br 136 s0_82 s0_83)) (br 68 s0_84 s0_85))) (br 128 (br 8 (br 76 s0_86 s0_87) s0_88) s0_89)))))))))))))

private theorem goal0 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed0 c hn
  · intro x hx hb
    have he := redFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red1 : Nat := 0x5000000000400000000000000000

private theorem redFacts1 : ∀ x : Fin 218, Bit red1 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 70 := by
  dsimp only [Bit]
  decide +kernel

def blue1 : Nat := 0x2000000000000000000000000002082000000155500000000000000

private theorem blueFacts1 : ∀ x : Fin 218, Bit blue1 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_0 : C (0x5000500000400000000000000000,0x2000000000000000000000000002082000000155500000000000000) :=
  ck 18 "VUrGzJjOxrCzONZUsssjcGeRvDmaHlG8uTHErssZ8GeUTZlGuXJlOTPKlG5WNT40sOH5Q5l0lxpm8JZT5ORych+XIs5OHDzDzhaacOPI6cqkzeLJpUp3JM44W3Do8l8mWZTKOdJpSnG5G7FjoyckzP4NPJjOkzw48YfjFOcpmK+UTh8aVOGzw2xJzkY7ZKPYnRvEelOGyeUmyy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_1 : C (0x405000100000400000000000000000,0x2000000000000000000000000002082400000155500000000000000) :=
  ck 19 "DRqXMOOTcqY01ZLhtksXGxblUbKqNxXB4fwnMy5OMqtI1yOTxfKOVTjK5CO3jGi6xxW5KbD8ZjSxHuG1Ra4ybDlceTYq0TrJXJl4aLwHdlcaPyozKxl45S5MPPEzk2HMrI545NOMw+MhfKosfIzcON5RnjRshs5NKTcrx5SwvC2VIfPIrlbGZWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_2 : C (0x85000100000400000000000000000,0x2000000000000000000000000402082400000155500000000000000) :=
  ck 20 "CljxljlpThzFqeFyyWZkvIfGMeZxWTuUpnDjYPcuJ0qxOTSV0qxnknKyqZyrLxZjTOw40cpnPymFqy2M2NYzKyuRxyZOeRxtGsfEo9heWNTHktJlnxZZkuRmzEePKMZzHyZhbLYzMnONyVj40PB5XOMylPJsWmNeSlclZlyZhtykr8SnJo3jIucqaManG5KfGY3IuZLLkrGw8eTJ+Mjw5ypHZeM00mVZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_3 : C (0x2005000100000400000000000000000,0x2000000000000000000000000482082400000155500000000000000) :=
  ck 19 "BNKPJGmM3Hkyqxj4mLl8Fni8jmPAryuHKNmxmLjTOYzPlMsxjrhsWccpjcpZLLycNLGmTs5Gw488lhs54rFqmLYxvKjlTxfKU5RseMs1DWVMrjcUrljbKZqVji7hmxnJHmNWS0OXPjDozch44+LDhTnOUfJpONHjPI2g8aX8lNmMzjD5HKeRpZ4csbDmSnK+NSsoZ5XHGsPipcpymH3JaWNORpXktEfJG5Djx7C8mhth+TDylymXlFcitlS8VjjaXI1OOH4mVZScccnxlmOQ2x8ZY0njYvGmUnknLOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_4 : C (0x400005000100000400000000000000000,0x2000000000000000000000002482082400000155500000000000000) :=
  ck 14 "WMfSyRx2NZG0dOUi/DOMbhx5MnLg8Z2JrI15MjYtGzw3jGnGZkrfKZgw84vHJWqNXjFv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_5 : C (0x5000100000400000000000000000,0x2000000000000000000000402482082400000155500000000000000) :=
  ck 20 "FRWh8OHxmsaRzyTmS4y2MVeTJlxjly5J0pyyyaNYxvGTnFOM3kqyjZeUzBuWTKbPKNYp0fGNxk5jUyeVljR3hjYvJsqeMycacmXBzkz0jSfKNMbh4dC2eDceVKN8Z8HpSw025UeHGyPGw7lLDeE45aNiOXGZHhxrylpxZeSY2NxTpybylMtLJO5WRsyW4dDsmvDYp5ZPJuKmYrFrmGZyjlLHw7k0xrxkPnGLOTKeMx55SOPJFzicLnyTpUbJrlKyeMsk2w5XySzpPE5K/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_6 : C (0x5000400004400010000000000000,0x2000000000000000000000000002082100000155500000000000000) :=
  ck 15 "DKcnHJTONhnHGuMryphjbMeR4rJU/GU7IzTjkzK4PGLxo/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_7 : C (0x5000400000400010000000000000,0x2000000000000000000000000002082100004155500000000000000) :=
  ck 21 "VUjR5jJo7G5Grw5bGlZHY1xRcuMsaZeVHHwejpONk2UK6WdGnjKy5cmYxnjUOLxp4sxnGcjPE5yLpTO4yY3Jk8pjU55TMzMaWU5TxobZGxT2NlcnymjKc5ho5MbSti05NLyFyuU2PhcdGlI3J5jcZlk8os5NLlXKZjfGOUbkmXHHlORsYK8XjJ8Zw5k+VMmspxlpeKWLjyoZh3ktw6xWid4saaNZwzTOVZXkzPItOHJsuFss4m0rE5djMpWycOON8WWNEvGxN0WH4mjY5ktOR8pk3FZuSN4dErjpRbxM6M+UWZnKwecZlZZOXkWmXC2VmjLLyjmK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_8 : C (0x5000400001400000000000000000,0x2000000000000000000000000002082100000155510000000000000) :=
  ck 19 "DypOyHPLIcWHxuXGOS2yllNxUk5zkcxmcmZ5MqpMeRy+EsvBvkF8ZZMyeHZG3xaY2TMuMqyyNjHiy2XKU8LkbkrYcnOUyrH5HGWM6NifkbI8jZKs/EOtZMxPMZnizRnGRnmjRvxVLLha0Nj4NnDaTRbGvlRrGOMp8bKVLjUmo+VGK9LyKWz5HJyrCye40nGjsxlKyxi5zlFZzLxNlJ48jZjjWMyZycObJoflFpyyxspnJVjjOPGleUcp4y/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_9 : C (0x1000005000400000400000000000000000,0x2000000000000000000000000002082100001155510000000000000) :=
  ck 17 "0k2TPKmOOR5JxzxjPDYc1DNp8XGY2VaHcMbJjnJlPKXxOYmcZsXFvKLRlj5Mca4VcnkchjxuZVeUNxo3RYdmVTMmTPleHI2jwLPPDuRKW7JTDnZPIzcaTZWLkcyuR3kVllwceVG5cpSrk5NjLyo24ajjiXM8pThs8LZjZYxvGqTmKxZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_10 : C (0x100000000005000400000400000100000000000,0x2000000000000000000001000002082100001155510000000000000) :=
  ck 14 "EPDTnC5OWGXRuGzM8pZGnHlSnMi58jknK4xbYZ0jynKjcpbGHo18WNRtlHHIrk8juHUN0v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_11 : C (0x100000000005000400000400000000000000000,0x2000000000000000000001000002082100001155510100000000000) :=
  ck 19 "BUpo5R2VXMlo2ZUaXxU4G+ZOYnKvGGcZ2WHMnllMaG4pz40wx8o5ZD+VFjsNpVjceKxsrGnGNljPCeWKU8qeK1JY/FqOGy4Y+G0PkcT8VjYy8ObjRjcZxlmWmWbE2M5R1Giz4Z3E4bak5UtJcVj0ZmvB6ksZ4q0nhyy4zLDsb4pZMtjNK0vFlS5GfDqDckvHkbiaXLSlZH8HYs0/CyY8cmjLYvjFbI+KNxuUacpjpM1lcjOC9DrjMPHxUNeG2R+MqWclNy4aZjZM8apyjjGs5Umxc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_12 : C (0x400000005000400000400000000000000000,0x2000000000000000100001000002082100001155510000000000000) :=
  ck 20 "0acmcapM5R4zNksNycvJqTYjc8ZhZR48ZZlWWTPjMsqUuJuXDVPykOXipx4zI2Mn4xbcjHKto1YxnJeGcbGZymNjPG5RcawXknjOwbLlMbocvisxOPJlrI6Fzjwbk3yaMysTjlcZoabOHeDdHFuGbKM5nKlVpeKOVlYydDpcl8qplgr2LOKlM8PKvixxtI5YuLyNaNlTjPB7FhbmYdlTGflUHh8ZYfYxMtnE2G2NhTjcNw2/GjYN2MyWZ4xnDscOHjPijsObJpjeLTJJxuGzgvPGOHOMs5L4yHqR8aJuMzLlLcZGc5Vsjjlv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_13 : C (0x40000000000005000400000400000000000000000,0x2000000000000000100401000002082100001155510000000000000) :=
  ck 19 "Eo1jkyyZWZzG4yU10bk1MZ5NxYctkbFXDs5NFa4uDxZvKJjseGmxvGNixeTHNCexaTcpLlWeUxuI8MXjLix+RsacVWSPKNi8ZuNwsbG5lS+UmjxNmTRp8Y44s2UOcO5S+Iyyscap5MZ2HHKfKcZmLxlgryeTZGzHH8ZmONHTKHjZS3iyycnHMqTLJ4dymWMuXlJzDyTyHHyeB3Do8Nkq/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_14 : C (0x5000400000400000000000000000,0x2000000000000040100401000002082100001155510000000000000) :=
  ck 20 "a0lZVwemkm41YeTUXLHJ8SnGXJbgu4sw24zFjhpaPK+TFNGtI5zxKcqPhj2LKVx4bcTQ+TWY0y5LylmWTJ40VrYzHK3hXFkxyvIrLFeMYefA8emZQ/hPDWwWLy5VMZWxnHyaY06S5MfGlHD5lMn5MZnKJxXwXTsqWMTxcLU8h2VYrTM8LlZPkcOcWMm5cNyNnxmVOUY85UbG4ycpnisw8XJpZMzyNZicuGviZXHDaPGVpweNi04+GxylxmZWxjZNitOTMZNl+RsqmWWLcjPEs8LlOTL8WUeR5HjRG2NeMycbFnkdRlPGvhsyrGcMH0NR7hrJWPDjyWljfKplTOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_15 : C (0x1405000000000400000000000000000,0x2000000000000000000000000002082500000155500000000000000) :=
  ck 17 "KXHJjxJuxjjnI6OpYsxnlTYbOTHkOOwN6HN8qkU8rLiwdbiwuFst0aHH5LJpycXGxLp8Bnca5UZeFNlStiVbFuVxyv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_16 : C (0x11005000000000400000000000000000,0x2000000000000000000000000402082500000155500000000000000) :=
  ck 16 "MxnHJOPDjcpHnKKTnhzI4vGeC8w7HJzymUZaL5Sco5WVxY7k0mZHF8sU4nJ/GMeZNjVMONoJ8fJeLGN8jGNxqHizxWMvlMHOMrxpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_17 : C (0x1005000000000400000000000000000,0x2000000000000000000000010402082500000155500000000000000) :=
  ck 20 "GWOGx5RnPGYw6LyeYsmVnyYnYasxp8oj4nMq3JZSnlPJUc2LJLS45yVjHuTwbNizGTxTxvJmTTZMnSHsObFlhZnGcXlNyk2PknIW+GTxaixxw3D5TTliW15LGxWZyaMbPKNLw64xlcbGMuNPKUsavFY1Gnyo7JouljPE0Xh5GcZeVSOXHjUnL8odmGw4+MWK3MpjR8OuGLMcvjUbJyXIc5Rj5SbLcqWkfJjmQ51lC5PFOZcUen5SjPFOLcphxszmhN8GNw+Uo3jMmL43FOTJO5UeL4pzKlsaM5Y8ZKfKWYszhxc4w1lxks8ZY3jRZcnM45UcqPKvDMuf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_18 : C (0x4000005000010000400000000000000000,0x2000000000000000000000001002082500000155500000000000000) :=
  ck 17 "B0LyyNHxpjnJFspLlcc5UmY+UmOyKuy5RlpysqaUq5OLSvIsVx5FnxmVKuMW/IyOcxZ4ZNceUyclYbceS0MXcHHlG5LPGTZOQ35RrJmymONONDlxnGZN43GRzmNGkvxmjYsqeM2V8ZkdJ4crjB8Pk1SnjJZnGsch5PK5KTjyYtOfJmhtSPkbMS7JuFiy7GcozH4bSw8ZWLcqaLli8qOS0q/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_19 : C (0x4000005010000000400000000000000000,0x2000000000000000000000001002082510000155500000000000000) :=
  ck 19 "pZaHFyVnDqHic55JYvjDnw44csyVPkyw5lxlT8YyuDsbkydNC5XlGlsjdkcPIrncak2WNGcmZll4sscbGcZVpcjMeHXlNMjeRyw2yR5srBuFb4sVsW8ixyeVkzjDscyM43KSmziZ+MMX0yKfjJypjO8ZlkynGXizmS0lsorG7IuTTxTpUneTGymymxmsYa3JpycitjYpxuVLkj3hypnGTOuI4ebCXlcaOTsjL4sbB8pM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_20 : C (0x4000405000000000400000000000000000,0x2000000000000000000000001002092510000155500000000000000) :=
  ck 15 "VLBujsWMbxJ6NyVjNJ8TYxlyHmYvKOmZR44Tl3kqyjsY6LJnHlVKvkrLGxjOTWyXKf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_21 : C (0x4000005000080000400000000000000000,0x2000000000000000000000001402092510000155500000000000000) :=
  ck 15 "FGeTkmK9JWYzfGOUzjHYzJOB/ZNKlysZhnLkzyo5Vo18Zh5MqbJ5VJawe8o5ZTKTTeRslsVs5U1hOxrHyZU5lHGYsl8ppwxl5M7g8w7KnKlWTPgzMuXLlE8orLcZlZSrmHK2xJl1hybf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_22 : C (0x4000005000000000400000000000000000,0x2000000000000000000000001402092590000155500000000000000) :=
  ck 19 "aWbI0PpcmYuMuWPKlksPcmUymVsaNcW4zHh0Y+Ml3JaUnipnYZWbTiljzDnymSbksWl4bHlBnjy8MpXFkeLcTeRPJONF3KleVNTGZsplL4cNK5c0kzmScrF5LMnlUuM+FnMGN1lJzxpWNWlG8Z8SbLC8o4flOMayuNTlTHGeFcMzzDeDySk7jTNxqRbY0qfJS4xz4Yo2VeKfJpWOU5w4teMbI5MeMsj8TYzjXw4jcPhcPmGynlDxpOcpHTOGPTjSzxuMcZLw7Kpw/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_23 : C (0x40000405000000000400000000000000000,0x2000000000000000000004001002082500000155500000000000000) :=
  ck 18 "NDc0onOONkVceLGlS9GWUcfxopXclo1OSPOLjKpZjyyaTZIv5MzGcmS6NKnDuULvJpOVfC1lUW5SPLMmca5NKcblKzPGVGKP5Kw6nJrjyi0bOMnKpLcajleHFnPDksuJxzJXjMNcNnJpjnGjh+TFnGK5G8aTxpZ5E8WZPA7Ljf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_24 : C (0x40000005000010004400000000000000000,0x2000000000000000000004001402082500000155500000000000000) :=
  ck 17 "Dxqw6cllw8aM5NkylvGlYbY1lNG8KzksuKyZPkypbw6M4x3I05OIT3GcaeHRuUaOclmcVTkbj41KXJnGTZyOTTyHj8VZYTjcmLJ4zHGmZfiOPOTGWcg/xWjljRuUOPlKyWeQ9P"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_25 : C (0x40000005000010000400000000000000000,0x2000000000000000000004001402082500004155500000000000000) :=
  ck 18 "BSjslZyaNmSyzhscpml5KzJZizyc8jLlHGTeFvJOUbG5TPDZLh5SWVyZzKVVlSeZM3iy1Jk42w6TNmxjTOfIZ5kyZsHhePhysVdhpc4eTMcmM2M8k2VwrWRcxw15UcxZy+SzGldGTOZUfJiceLM5TLyJ6Dw/kk8ZlcotxpJ6J8nI4t8aqNR5GeNLOSnMZcqZT5KY2cicp6MtHweZPFjMszovh0XQPsTmHN5JylcWjxkzmLfGTYpmR7KbKObjDZXDYs5jPjSsamWZcZM48qH40ZXKUfDj3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_26 : C (0x40000005010000000400000000000000000,0x2000000000000000000004001402082510000155500000000000000) :=
  ck 19 "cZzGPKjLZOJzKxnljRw8VjxxrJjZMz8LWYtlGZbG4jh2Uhr4sW8Zk0p+TU8WjjJHeQ6nYqcqNkt40y4tKmyZeLJcnGLxmlmHJeSvhw8cHjh/Do04PiMZ7C8y4yj5MdJlOLOK4zJT4bR+SpzGY0lZ4bSsZ5U3DOTTOVK4dLw5HZH5Q8acOyVnKThzXyVk0w+Dxl5HE9MpbKnlK5MqzkZxlnyVLI54Zsy5JcPjRVycYvhqxbKYx4fGLf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_27 : C (0x40000005000080000400000000000000000,0x2000000000000000000004001402092510000155500000000000000) :=
  ck 17 "MLcR45yZVZMlx8Y0zjHIvHyZji2KNXGY2VMfJ8U4bZWTMaHuTLI3YfFlU5Mpll4csNZjcYz4ycw48ysYeVTPkpnLJoc55MaXGYtY45cWvKQnlzJ4ssjuMyXGGa45MfhxlofLIdvJh5LJc4S5LscOWHGdktcZi4zYbcY2ZVJ+MZcNxZWORzKyZ5G8TjLcHkzlZN5KjWzkdI8MvGjpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_28 : C (0x40000085000000000400000000000000000,0x2000000000000000000004001402092590000155500000000000000) :=
  ck 19 "BTRUbZxLqUzONYzcZoeGpXE5xk6eJqWYdxspjTHE7w3G8qZSuHHZMbGnkayky2Pk0ysWVLwdmTS+MxsLXLJOV8ZRleNGeTVGxo85Mcx5RsmOKnI3GeFmexqZC+RZyzyMc6j8HWF5MzGa5RsaMzuTGjZxWpSsW5LTxmXDYZ4tvE4sy6TYXKNPMZylrJlHjY1xjjjxSzeK0ZLG43jMpyZky45SeRbJ3GOk4k8p8luUcLWVY8jSuOLyYc8Zlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_29 : C (0x40000005000000000400000000000000000,0x2000000000000000000004001482092590000155500000000000000) :=
  ck 20 "MaTyqo2ZMmNzkcblhs5KbGyzJlcsbw4sxZPG44ccnKy8OOLLjRo3PDozHYc5Mqw/ErU5NGlit5Rxp2LMci4nZM8nGXjJwe8jU5NJeMpxOXONRlm4pJ8PE5lZMfK4nJPlJynKkaZXPIU8bpVsUdOjlSssiuxOY8VTll8lY6FnLDk5Xh0bHHkyz5JcPNFsmaONORxxc8Fulcqhzf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_30 : C (0x100000405000000000400000000000000000,0x2000000000000000000044001002082500000155500000000000000) :=
  ck 17 "BKbKZU0ucmKsuKVc8ppYXHjcpo0mxmXOHTxY6Y4cm3KHZR0smTLizLH4wXyeUpx8qZYzOHNLDuTMxs4njRsplWY1cjWR8mlxuTK5KoePLhl3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_31 : C (0x100000005000010000400000000000000000,0x2000000000000000000044001402082500000155500000000000000) :=
  ck 19 "MZxypNnFyY1kPHjGl8qkbDjT8h5MeKR3Hymo2VlHEs8pmVZUeeHSpky5lcpLpeF0MeY48TlSnyTK43I6GXxqhtMaeR05TLZGcn8LlZKZzlIc2UvEvGNDfkxpWlOJ3DmVOSc5ymTlOLxoe5GpzIPymNwx5UW0aO8TicvxNlZOQ7M5MxisluU5xlcR5TZeMpZSvGZjZympVspoT0tjL5Syiqcl8jnyVpicacycmnkU5Jm8K54ynUknY3Fh48nwxs5GMuXGsqNeRcyljonYrMyXGfFTjNkzw2cpmZPjGnKcyYdPGZxpU6f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_32 : C (0x100000005010000000400000000000000000,0x2000000000000000000044001402082510000155500000000000000) :=
  ck 19 "CrSmMeR7GZZS4c4PJbJZeK0qNh/GjZlMpVuHGsqsYz5TMOOxahueVSypwdllTxg+JXnxi1lVK5TwovR5NljGcNNuHMqsbIbSuTj5FjnFonTyU+Q8NsHo8smk+Go7GPDxpOW4clp8lg+LThg85cUeTxrhlyXOUY5w+Mqx3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_33 : C (0x100000005000080000400000000000000000,0x2000000000000000000044001402092510000155500000000000000) :=
  ck 18 "DDWWU4ybORmi8qbG4cxbIWzjD3IbZxidkcfKWOFyp4z8mjSsbljRZSuUZ3DcZuLGLxpcpnhsyqZcjp8g+TmNMo5yT5GtRsaOLyWRvFnlMmTcjXJlypxl4yPCbLjcVaJuRy5SNzXckmHPjD5GVsVxajiPSfhcaPGYzk3DM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_34 : C (0x100000005000000000400000000000000000,0x2000000000000000000044001402092590000155500000000000000) :=
  ck 19 "GpjyLWMdw5jocZLeNxmOUvJmWSyy5ZXEuNTOUpZo3IvJXJjS+TNC4Z5FqXwzotT40kybhtcZZ5JyniwxnRZvJUs45hsyuVw6OPw44ccXkzJxeUrLkcayOh4L408ouPJmM5YrGk50neSZxmk2KyyeyLJ5HyhzjlnxiuSU5xJvFjYzlQ5tkvKTitw2D0Wyp+MB+YbhvB6pXDNlYY88jOYZyObPkyOPGkfGPFi2ZhsxuJzxNuMcY45ylrDh6TQ/EbkuPJR40flSk8qTWTOLyY8LLjMnJjcW4ly8oqXONUxpljPiZPFyLmx4qfGZWOLZMmNPhjxkz/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_35 : C (0x5004000000400040000000000000,0x2000000000000000000144001002082500000155500000000000000) :=
  ck 17 "aMeKnHG5Lw2om3E45lRzsTWNS4nOHg48xWPDm8pjSeQ5w44yZ8o7k1HFTsZslk8ph5VvE4blKeMcTTlM8Y4uMfklnDpsNxG5fGMzktYWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_36 : C (0x4005000000000400040000000000000,0x2000000000000000000144001002086500000155500000000000000) :=
  ck 19 "DcWZWNhW0mnGZcaYuk3lRcizh03kiPxhzG/B6MzkqwvF4yzEpe8GzjODbDRri3xS0kc7FUe5GtJOTG5WN4ybJZR5ZYVyvJaLPA1zkzHirH8WUY3GuVMw+HD1YZPC45Mryp5Uaymf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_37 : C (0x45000000000400040000000000000,0x2000000000000000000144005002086500000155500000000000000) :=
  ck 18 "DSslylTTspcqOaUs5R5zGVyWSynlHHkjxY4seXjVG8MZ4xjsGjeRvlSL404fC41lM5B5N2VQ7C+M0yU4NbZKcvJZzw4tMMlh25LPjKG3Hg5w+MY8HcZyaOUc4xsyrymK4NuRuxmMquSy5D8Vv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_38 : C (0x400005000000000400040000000000000,0x2000000000000000000144005042086500000155500000000000000) :=
  ck 19 "BRYyZ4suRxnDZ4aNxYx5Udl8LTmLyULclq4ynizjGlObDO8NUy4zJZnirMcWplTPhWxcpxW4ONnDK5LhsvjGOVWXFTjZSzw0pzYsuU05yjXxRc2E8qxo5ToZxTmxbZSsP4nMbg05wy8PJlmTGp1kzJfk1QyuXw4cZD41M3GjmPJ5NlGywujeIeXKcM5PGZN5NLTRXUlTHOWxk3jBzh5yM5dB/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_39 : C (0x5000000000400040000000000000,0x2000000000000000000144405042086500000155500000000000000) :=
  ck 20 "aRp4axjeMjssniY2Tk3LKypeTJxo3FmcsjsWcnimyWPJHkx85EfSaOcaHNxM42TjRPylYPZGbyHZDeUs5OHL5JY2ZycG4tZMvJiulR8WKeSs5S/BeNLiXGjcZLFbhzhy8mNxNYmPlxlDmy40aVflRM5XFaOLVwrLzjKNxyxlM5NxZh4bDnOS2GH5MqlvGhXjI/kG1ZyrHKo4zyYtRnxuLDWyY2S/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_40 : C (0x5000000000400090000000000000,0x2000000000000000000144001002082500000155540000000000000) :=
  ck 19 "FNjnGY0cbJ8i7GqMeR3EsZ0K2eNSY8oe5Ssyo+KycOxHwspzkszHxV8o4bI3k4pxw+NNRY2VwzuMsyyspWVyyVk4nLYcbPjJcOXKaPDjaco1ZNHJ5StjLH8lOS5UWy5FxpZuJyzB58jOheKtkw2Yz5Mw9HFH8aZMeS5ZQzjM8bDllOnw5qOLMo7g7JZXIfIZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_41 : C (0x5100000000400210000000000000,0x20000000000000000001440010020825000001555c0000000000000) :=
  ck 14 "DSVJyl5LMasmU7wOLxyHfIPIeTPxVi5ip5HOM8Y6KlejMdJp4xpcbY0rRs2K0peU0U6OcaG5xYzxLZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_42 : C (0x5000000000400210000000000000,0x20000000000000000001440010021825000001555c0000000000000) :=
  ck 21 "LNJk1jcDdUniy42UZlPRZvGVhx2OaVMbw4di1htg05WWcWw05TK5LZHZck0xuTZ4yN4aZ0Zh9cjWR4w7h4xYuJ8jkWPDvKWNjM2KcZD8r5JnTLDojnpSxU/DkxeV4zJlPYcVTlxpNjPxmTHoynFp4zLKnGxsalXE405Kc+SyZbhc0aRsvBth0XyaHHjkfiyxyOTxos5TOxVnDLiP4w6XGaUnPKotO8WNkZZZHVuRpOZUq3KZsmY2eVKSx6Ry8mTYzyONLjYtFz5JjdJWPKjUnis4ZrPg8psyZOTSXsZjsah+RHL0w1PGcZk4d8ljoY84M4x2S8K8ZoxzlWPlNDv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_43 : C (0x5000000000408010000000000000,0x20000000000000000001440010020825000001557c0000000000000) :=
  ck 21 "s0YtOkuDY9jNykseOcYO5sppjTNmHLU4zGzlOGLtPBxzSNmPRi5ybFlnlMpVyOcbE2vI0mWFn5JjozPHjJ4dKNy8DuG4xOzizhnFpT5Ma8mmllMcNXjRXNI2aZTw+UZnKrE7hyuMrLUo3yllhtDspZS+I8ylR5xY8Mn4smeS5JNcjbJWxo6WvJpZS4y5IeyZeC8meQ2TcK2SbjKvKKx5eSZmNypjxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_44 : C (0x5000000000420010000000000000,0x200000000000000000014400100208250000015d7c0000000000000) :=
  ck 17 "BRywXk6UnLjE2fFjkxpXKWT4R5cacTOU5VeLLE7iY0dLyky8Vkz8qZScynF4yxuTGxyNluZR0rI2k8WWjM4y1yXGpuRscjYfKPFjOcpa5JnGyYjvGizLlHpGcyz8k4nOUPS2THHDisqW8pjSeSflOKkcukvFLsNlW4cZmzFbjGnFWNNK5RvJcaTlMvGZZPxjYzORy4myXlMyeJaZ4c0sozbMobOMdnGplYzlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_45 : C (0x5000000000480010000000000000,0x200000000000000000014400100208250000017d7c0000000000000) :=
  ck 19 "MyspozPKrJxbKZTMbG5OM5XKkxxcyTWZ6WM0jyqlSrXGmbwO5WNHlTFeGyymPkXyZoY9xajk1Hhyy5S5UeYdROZcryWjjTjGzFbKjWmUs+Nhp3Gk0pO5OZRbYrMyhnuKzGPK2VUWXTFqHuS0ZyLlv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_46 : C (0x5000000000400010000000000000,0x20000000000000000001440010020825000001fd7c0000000000000) :=
  ck 20 "JnJyhtyM6U8alozw5ljLcMZ0Z4yeXFky5HOQ+Rso8mw058Zi1kxycpuMzKuRk14PMZXI5ZyYeGvk0cqlcmNnE5w2LL4lzSY6VU40jxrw0sbZVymlpPFplPE5HOTjMr8WgfONLD0uG05HPFOOM1R4zMbkco2XjGOXJib8TkazlDqw7JZXGjjyK541GjPOVKNaycY/GlhycxZsaWO5MWnKj5Kxk4zLlDt4dX"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_47 : C (0x5004000000400200010000000000,0x2000000000000000000144001002082500000155550000000000000) :=
  ck 16 "HHEyyjTk84bFmHTleRzLxg/Is6RzMpNk3xWVmDjY8NOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_48 : C (0x45000000000400200010000000000,0x2000000000000000000144001002086500000155550000000000000) :=
  ck 16 "MybBvGZcqkcmxnirsplNpScfGZTSnE4+ZHRWNymxoz8qScrGWVmLxuM5KOyOeMcVpybwOdljSbSx8llmZYxjRsbnlHLNRZU7OKj0h5tjHB7Myqv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_49 : C (0x5000000000400200010000000000,0x2000000000000000000144001042086500000155550000000000000) :=
  ck 22 "stRk5kWWznKjo1OYy1ynJHhs8qi5Kqw55VKUvHhuQvFsOcmZLYbJ5jNysNk28MnDaWZk2cU4zhrxR6TlK8o5YdHM40OeDvGU5Mp44sybJO5eSwfJli40mvIPnJRjeyllMuSz8NUWNxjTwymzleTJxtiwdshuF5HNycqR4xeTifhywzcqaOM3KZjnFg/k1GrE5cG1smOD2D5Mcn8jNDeZSeMaPlGVxsYsTcX4xMa5MbJfJXJZYt4xZLGZeXGMeMvPKhnlMNsNnLjTGOXhw7kOLbGY5cVg+VH4W0yPGybKkri+MeTSxrIzyTsVOPGh2M4rf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_50 : C (0x5000000000400800010000000000,0x2000000000000000000144001002082500000155750000000000000) :=
  ck 19 "BHpHHjK48qR2yaUzOMyxkceeXE5OmWTQ5zjOGyccPJwuxnlUyXLFjZyYPYe8qMuQ5yY+RyeVHFR8Y5XE4uXh1MppxrDsLqVfA+Ro1seErcybKWmUznjLGnKWTPjFPDvGlStZVFyuHGnHKjxmZJcNuHkrKxsOZyk5yTP5TMqcjizwxnl5TE5slnKjmTPiPDZxpkzOPkcZmjyZcmOZyoPLozyZTljHxopzyOXFpG1lXyMdkzlLJxzKM42eNDcbSbMk1o+MtSxssVs5JsDs6f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_51 : C (0x5000000000402000010000000000,0x2000000000000000000144001002082500000155f50000000000000) :=
  ck 19 "D0ymTJzJLmZynkdMyWyTnjTG0sVllPGOjFrPGMW5M8k48KdoxrH8ZaGjxdF5DnJnlMaclTxyMrZY3GOLFncYs43kOzMpplbDOVouPGmj8FOL5LG4bI+GyzGWix4dHXDi4W8qLZZ4pyafKhuaWTTGpeKNY4tcmng2TcaXMVrhcPSOZNxOcTuNDsqU7KfJijbjYapZHGzjYryY1Tkzwe4cozZcpcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_52 : C (0x5000000000408000010000000000,0x2000000000000000000144001002082500000157f50000000000000) :=
  ck 20 "BUoraXGTmNlPFi2cqMc5LNOSnMcUuZXksx8iys4zlTxanFYbK4rTjVJuRxmTyjjcmYs+ROXCsp5LLZNLlPGWxpVlOVbGOOT4Y3GlnR8aM6LQdnDuVKj5WNNGNZxjsjleHFjKuXI2Nxj5NMxssyonMfxozHM5LmR1ksrJjJp8ZZPFnlLGVjMtxpcY4zaNymaTNktOMsszwz4zMybGfI2Uy2TZNksbFM7KzJl5RZw4zyrGHY+MxaG8octni0Y6WxmYvGTl5JbFrGM3Kaf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_53 : C (0x5000000000400000010000000000,0x200000000000000000014400100208250000015ff50000000000000) :=
  ck 19 "p0U4zybKkrlKxs8qNhms8SeMbOSxjdYPHHONGXPEzkzM5Ms8aaSnHKuVMlOeVLGxsrik2zOVcmlTTjlZOTGxPhxxwvxmmLTkysaeLLLDlceVLJxot4w7SNccjZzMaHGd5TMcVkuxiejTxaFuTPEzjRO6THcVjjNPizGysZjanJpxaY1TKxnlNLjNiydw6SuTNheeLJsnFpZxlOmaPA3oOXcaMrKWWeMpuJfCq5UbGZfKUzjOSeSvGONLkTZxxw7lN4zMsZM8TKnpljVi3JZMyS7hH4Z3E6LHEuZ40mPFph5uU1Rjy8qaRbDZ403I6S5S045f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_54 : C (0x5000000000400800100000000000,0x2000000000000000000144001002082500000155550010000000000) :=
  ck 17 "BSwc0a40bjTis3GOlMNcclmFzHlymWfGY4rJnipxlx2NLYbFuTJyzMZsY8OU/KlLi0ZyMvJlPlSyK5ScuxNlozuMyZONFnyqWjU8HeFHyWyWi0vFmNjPyYdSpPHlZDjg8L3KniscmVcos8XJhfxqOSseLUuJy4cpxniuRnLJytGZjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_55 : C (0x5000000001402000100000000000,0x2000000000000000000144001002082500000155d50010000000000) :=
  ck 12 "CO0clVsqjlJynxOJdkblcjGscqZxVniv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_56 : C (0x5000000000402000140000000000,0x2000000000000000000144001002082500001155d50010000000000) :=
  ck 17 "xnDjkdG4y4fFVMNl4Oy8YmcZVNzEo9meMZT0TmJ+Kyzcajh0WXhsWZ4nRcllsPjHKysrKpvI4zY1S5gy26VUamf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_57 : C (0x5000000000402000101000000000,0x2000000000000000000144001002082500001155d50050000000000) :=
  ck 17 "BGZVci5xpNyWZLlJinsOZlybyOaUnJj8jlHKjsZmZnizkzJZypw5bimazPCXZTjLkzONlRrG5UaxzkdF0NzKNl5HDaNXyaLlNMnkxXOKPDwfP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_58 : C (0x5000000000402000100000000000,0x2000000000000000000144001002082500001155d50051000000000) :=
  ck 19 "CpyY3E2FuZxpYzksnTTJuUcsvKVk2TOMrOVSZzJuNNxTmYseUyayfGOYzDuQ5yZXLhrKcuHXJk6THRuR4ylcod2TSzixpyXTxY40uFs5ho1yOblDjyGzylKc4cs+Gw3GNiy8OypWOypOOTxpYt5TSpOcXKWHPw5HY1VjTMuM5Myw5caVnklyXGY3GpeRW0qNY1csqmM5WcqjhW2Hj4tJnGVlxqOVmTJ8mVyaWVlS/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_59 : C (0x5000000000420000100000000000,0x2000000000000000000144001002082500000157d50010000000000) :=
  ck 22 "CmbGnSLcynGNZB8xmfKWOliZ04cXyU5WLHhs5JssmZyjM3JTzkOOcaLGnit4syrGqcKsbZnKk5TjclJszlSzZTLL4pxkqzcVlZljRxuNk3Fmcq5EdZYvKNHck5ZM8pTyUeLY+UpWYq9KlpT8aOMXJTrjQ1nGnlHGOUrxpxTY+Syxw7GeNUYy48mUsrlPIy7I4rxi2Y/IzlhsuJ4w2S5cyjk1Lj4cpmjXK4nHGLcO5UyypNmccqZVlknPC5mmTnGJ54XQ7hxlnJmcjfJlh44NyjeRaS7IcuNKxaXGX5S5GxsY8acTxh7FljeGbGjLybkjxh8f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_60 : C (0x5000000000400080100000000000,0x2000000000000000000144001002082500000177d50010000000000) :=
  ck 17 "RyMc4tHhyZzIrJuNh/JLk4nE65MY5mxuTGOM43JnJpw6NGnOS8VbxY2M5U5GnGZjzlRcmYzcZSeH5JxyOclniR5xq4mU3JnFmcmZvEbkl4eTMOOcYdkuS+VjLSmVjxOY5UrJXlyVOWXlFyNyxyWHcmnxmR4ccqtLB4b4xo/FjZF5M4PDdjNjFsWyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_61 : C (0x5000000000400000100000000000,0x2000000000000000000144001002082500000177dd0010000000000) :=
  ck 18 "EyymLOUWrPI5GyvDY4s5xjYybJk8ljR+GeK5M48mVh2KrHjOUwejXKvDklspOZcjluWMlsi+TFzGyVsma4pPDeTLKLPGnGlyTjk5LS4rK8oeLZK5kdjN4cNyGeUXHjLSqybKYzlvGocvI44mdTGflKacbJodDO2UdyaUqy5JyrxinNxWY0sdyTh0nCdYt5M+HGNPGymmYN1xRrjMtY0pvFpYk9F40Vxrhc8pZmMscOzjKrJPhsl5GczPI5jG5k8ppJ2RseUsjcq/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_62 : C (0x5000000000420001000000000000,0x2000000000000000000144001002082500000155550110000000000) :=
  ck 20 "ByHsxoxWcjTLl5UrJtLKZY5M0bHJvG40xk7JbFlyZKncqUrJblWS8Y5kuR3iVhrdJxhbPw1oxnKmwdyw4Xi5UXG5Ulvkh8aHnJxmeVGZZaXMaNlfFjiT45VGaclxcaaUzlXhcTsmcR5Yc2xlZl4mTccrDXJ4NypmbGcbGU/GY4cjbRl5GTnGnI4fRuTC8ymLcpNcGcT5jFvDaV4yzJsZcNnxJl4x0anFMeZHwtHZyLHOTRi8Z+MxxZljDfJqUY5XZUrPlGjaONxZpljXGiuJ2NxZSWT5TOfJSa0YeTHxZyiziyzLleKSeWXDkq5FnSPyTOeUcrMmnJrKOj5GrGU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_63 : C (0x5000000000400081004000000000,0x2000000000000000000144001002082500000175550110000000000) :=
  ck 17 "E0mlcmYw2xuDlyS7ymWK5GeLKpmXOUzYbLxZOOYo8syuRl0rhqlycZ48aNkrlOMy4xzKmfCeHhrLSuE8NxjnOFzJyf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_64 : C (0x5000000000400081800000000000,0x2000000000000000000144001002082500000175550114000000000) :=
  ck 13 "UssqlyZlSZ8YrkzSPM5SnLHwuVYmXG45UXyOWZGnWFuMsf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_65 : C (0x5000000000400081000800000000,0x2000000000000000000144001002082500000175550914000000000) :=
  ck 20 "RrGLpJzix8pY2WVOLJZmeMTaXKuVMY/KZQ2yxpxp5WDjdckdG5TSXKeMyxlxp5TR3GZTjMxbjMyzlF8lLKceMyyeSnLIptZU8UctjXlLLMbGZPE2U1xlkeG41yG4yueUyKnG5xs4tLI2WcqmIueWMpnwx2TymWU5cZnisOY5VyJc5SZ8Ky48qSOw4ceuRcOxuUPciziz8huHHjTlSseNSZPKovK4mPGMslvG5Dw3GZxameVRcanGcaVnGuLMWMuTkyvGlnGPGfFjh4tLjSceTJlk43JrDyjYzjiz4bMZjyl4zI8ZpuRcaxsv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_66 : C (0x5000000000400081000000000000,0x2000000000000000000144001002082500000175550914800000000) :=
  ck 16 "sZ0li2cVsZUbKxmZLXFPhsrGx8SOycya5MNy4XM0afE42LMeJrPGZiyx5SWVZ4xbZMxk8M4x7C7I5R5ZxOeJsacOTyjyZlyk0bHxR5M0mcl/I2kXORzYci2Nw2uRyYtyw7knJaWXDZ4pscpY2LeJyccV4XQcfB8ZmHxlyYzpv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_67 : C (0x5000000004400201000000000000,0x20000000000000000001440010020825000001755d0110000000000) :=
  ck 19 "FJlwOeS2jJnOMtSxp8Zjg7MLZTzBtZmN4mXKUebGjaPicZNw1xl8mocsNPlOMM5ymTh8Z5KWmH4dGOTyOJyrl8jmZZU4dHg3FzGU54ssWjZkzPGZPENtF5fDY2FzKcnE2M+UjuVLDY1jxZjeJcbI2Ky2R+Syf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_68 : C (0x5000000000400201000000000000,0x20000000000000000001440010020825000041755d0110000000000) :=
  ck 19 "FFmysqwzKzh08NpDeRPLjwrkNlzhlzi1MjyqVjNjPOTI2cxjlXHico5yWbxOKzlUawuMdk1xnFpeHS0fKlOMeRzlTLMuHKXK40sNjnLkxclsZjLy4bLJlxXMj8Y1jYzOTlWTFlbSWTZXGllHONOUz5MOxlbI43KVmRyc5NxSumWVnxjmUY48eWSTG55FxY5ZlM41xqWY+HNOMxZcqU4bKncqjUc+SyVTclnGhnkh3HGeUpvxo6kceHYxcjpxpXDGP5SYfDrJWR5T5RaNxhqyZeKcqeHKfDY3isyUuyaHpR4ycfGY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_69 : C (0x5000000000402001000000000000,0x20000000000000000001440010020825000001757d0110000000000) :=
  ck 21 "xsnGWLjccjjTLxrJZyOUZzi0WVx4o8WO4ypQ3yR+LMlZS45XJ0M2k4zlLOK0bGsXJnlUz4bRo2WcjSXJzJyl405nGOU/IzGeSyrjHNFh3kysObkcsxrlJycsjjpVmN5FZLxryqOMZ5NHKeM5RbHJorluRxZZXFNPlGVqTKp3LJmZNlUrlcqWU2Zissr8aaRxnZTLM5Y0pOssalPMWtkmcrHjVHKrSayo2cZV4scyVZZTyTo5NZWVN4rGZynFfFWHWS04ZcuNjF5VGxrHDOUXYtizK8LmNiz4sjmZZxpyjpMZ+VUZky2VTnKWbKVReweeKspjw5M8mOMcyVvJcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_70 : C (0x5000000000400001000000000000,0x20000000000000000001440010020825000001777d0110000000000) :=
  ck 20 "MpWTPGZHY0c8yo5GzlnGlZFXlSXD40zcOUyuLRnjMmylnLFp4sNlVyU4c5yY5Vj5MsnOQzsNspZO4ccqh5OGbxmaM2NDfFh1jYdK8odmYl8amNGytKbGO5SsbI7KN43ibFyyo4azxljllkzxjkpcbyLOHF2yMylG/lTGWY8qh5TypNh8NpN4szGyo4axuG8pHZVjcmVNjWJybg/lJYcc4zlF8mZk5WRj3ByeOVL4sySjY+Ybyo0ZmeLlMc4Y05fCstlTYeUOMfJZcc8Y5LDeTU/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_71 : C (0x5000000001400000040000000000,0x2000000000000000000144001002082500000155551110000000000) :=
  ck 17 "VRWTjSnRss8NobizMZ8h5S6TitKm4zyYsWzxMnOOZGw8LPkZnMiro08Y5WHPkyfGZjOU0OXkcss4zhqNW0nG5KjzJh+UyyTh0nxOs8mLF4w8NivjDnDnKm4k7FZyZK+FwW8NTjXGmRzoylnw5WRpz4bGcOjZyZlXI5WZeScacaVZXGY6NK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_72 : C (0x5001000000400000041000000000,0x2000000000000000000144001002082500001155551110000000000) :=
  ck 14 "w+I48m8lOMszDrwNywr8pS4pzC7kzKNjcmbxljLC2PjRccG40W8Lm5DONZycHlHsObwzismeMNnGnio09FZv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_73 : C (0x5000000000400000041000000000,0x2000000000000000000144001002083500001155551110000000000) :=
  ck 19 "FLLDkeTK8WcRpbGOTOeDmcZU5OMfxS6Ma42SosZfEs6fFMLcyyOeR0zMpnlHMZjcm5GTjOHHyaY1yTaNeNGyplzw2Ti2MnK4VspYd5NMrSY5WGxlx42G8otljcNjkzONlyOZuSsVbGKsfFqGt5JjYbxk5PEzLlNkPh5KfFjmSulS18SR+MZ4x5OGcXGZPLI2ZH5EubGXLKh0N5xh5R5ckdkuMvjHDGM+OSbyWPKNji3Is5hll+VSHSH4sybypTxlmUnPI5hzv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_74 : C (0x5000000100400000040001000000,0x2000000000000000000144001002082500001155551111000000000) :=
  ck 19 "EWS0ZrpR8ZNxmTHzJxZLi5GzOSsaNdGmRmzuSY5sbI5yo405LTk3g3Ksw7J5NFypOUvIH48pllZ8aNOTYc5LFlyOZH4mxZcuNGnwuaG4zkdSuKycuTFk8Nk+UzKxxnlMpw2iuc4sbDXJh3DmbJaZL41MTxrGal8LLlTjlMsrlTKzBdi8Y3hk7JzJZeQ3JnGcqlmXFjcpjKzpXkOXI8alZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_75 : C (0x5000000100400000040010000000,0x2000000000000000000144001002082500001155551111001000000) :=
  ck 18 "ETcbGLS7KpZOcozYpbS5MqOY8sW8g+JsuNk5HJzGYWxj41jLH5ScqLYy4sfhmyNkfCnyKy6L8OYrYuZUyWcp4xys41Gy0cU4bZlw41Lxp4rOJcsZXKOic3jGPJZjsnyWLOLHNGy4bWTQ8VbG5SXLGLjNjcpo/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_76 : C (0x5000000100400000040000000000,0x2000000000000000000144001002082500001155551111011000000) :=
  ck 20 "VQvKNi42MtNFqTnkxi2NjxmplKnOGp2NM8acaNONPlLLJYcs4bHyPjFozyHcZw5lRW040bfDjYxxeLFyjxU+JxuGOo9DZi8WbkzI8rksWpOTZyWnyji5M4rHRuM2VJx5UOxsmbJbizJcsaWUq8Ub4xjD43I5xZ4zJY9IzTOW8ky5KT0XGeHRo5TK8OVxMeVlxYPH5JxbG4zFi5ymTylsXJyqZ5Sh4rLyi08v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_77 : C (0x5000000000400000040000000000,0x2000000000000000000144001002082500101155551111000000000) :=
  ck 17 "DScnGljWSzlNHK4Mzkdh0fIeTcWTky+Jpl08OY2RszYydHMpfKlmUmzGM3hnFxHjsjmWMy/BuVLSp4dh0mlh+HJw8eE2mTcbGcVpGxzJ4xzxuSWLcwF15WyNHFsjZXhscXZMcmZxHYd/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_78 : C (0x5000000001400000400000000000,0x2000000000000000000144001002082500000155551150000000000) :=
  ck 16 "DJjlxS5ZMZxT3GM5TlNNylYrOUV5HOGdHcmTMs4zJ4ctclWMuMxnkZlS8NHGxp55HjGbC7MpZw45Mx3GWWNZPI40j/KmHOMOVzkmLw28ZjYys5MsltjMxLv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_79 : C (0x5000000000400000400000000000,0x2000000000000000000144001002082500001155551150000000000) :=
  ck 18 "CsZizh1xks4rjyodKyXLisXMKfjMrDjOG8ajoeHL8HGU7kzOSXJeJxsWWVY3lGxjxksuTxozZYdDvypHGMzDnweHYvBzGeljUa9Eo8o7km+Rxh+TJlLxYtONcpkyXkZyWeMZeMXKZHcVk/KZOS40ynJOV5Sm5UqtxmHDlNT4OjlPD40OxYuN4xtMZOVGfKqxl/Dg+HjMWljZypjRfE6HRa+SjmXB2PKHKypsfJDnhK7jG3FOh0nK5GnKePKPimbD0NcWMY8a4ZytLKeKY/DOD2NbGR4m/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_80 : C (0x5000000001400000000000000000,0x2000000000000000000144001002082500000155551550000000000) :=
  ck 18 "FFotxxcaYL0pT8pLjQ7hzxmmY5yks5NlM5MrhdJx8mFspXhnKmNxmeJxxnIzmjRzsqpWrii5cnFsHk4sbGvI7hLPKOaY3KZyktyjuUlcOjLLJ5yZpxqNY3wx5MeRl4tMuFnJlllyjHllPE2fJLjGZnlTDZZeUZxsp4U4fGLLyeGzJnGZXB1lHit4WsqzHlDTlOU8TSuVw4zh8jv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_81 : C (0x5000000000400000000000000000,0x2000000000000000000144001002082500001155551550000000000) :=
  ck 17 "BSxjlHyTM43IuHYyyeUj5KxrJg9xJ4xw/JpL8UNcmxHleNJxLiJ/KGpeUXyWYc4xZzyWRnJ44jlw4y5PPKY6ViM55LL40OmhuK8WOUmydic/By4seTE8eGypeTSYfGZRmPxaZU540jZrGbEulTH41JWGfRplco5HF/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed1 : ClosedState 218 (red1, blue1) :=
(br 92 (br 94 s1_0 (br 118 s1_1 (br 115 s1_2 (br 121 s1_3 (br 130 s1_4 s1_5))))) (br 94 (br 52 (br 74 s1_6 s1_7) (br 72 s1_8 (br 132 s1_9 (br 152 (br 44 s1_10 s1_11) (br 142 s1_12 (br 162 s1_13 s1_14)))))) (br 120 (br 118 s1_15 (br 124 s1_16 s1_17)) (br 134 (br 88 s1_18 (br 100 s1_19 (br 118 s1_20 (br 91 s1_21 s1_22)))) (br 138 (br 118 s1_23 (br 88 (br 74 s1_24 s1_25) (br 100 s1_26 (br 91 s1_27 (br 115 s1_28 s1_29))))) (br 140 (br 118 s1_30 (br 88 s1_31 (br 100 s1_32 (br 91 s1_33 s1_34)))) (br 54 (br 98 s1_35 (br 122 s1_36 (br 114 s1_37 (br 130 s1_38 s1_39)))) (br 52 (br 55 s1_40 (br 57 (br 104 s1_41 s1_42) (br 63 s1_43 (br 65 s1_44 (br 67 s1_45 s1_46))))) (br 40 (br 57 (br 98 s1_47 (br 114 s1_48 s1_49)) (br 59 s1_50 (br 61 s1_51 (br 63 s1_52 s1_53)))) (br 44 (br 59 s1_54 (br 61 (br 72 s1_55 (br 42 s1_56 (br 36 s1_57 s1_58))) (br 65 s1_59 (br 55 s1_60 s1_61)))) (br 48 (br 65 s1_62 (br 55 (br 38 s1_63 (br 47 s1_64 (br 35 s1_65 s1_66))) (br 57 (br 74 s1_67 s1_68) (br 61 s1_69 s1_70)))) (br 42 (br 72 s1_71 (br 36 (br 96 s1_72 s1_73) (br 80 (br 24 s1_74 (br 28 s1_75 s1_76)) s1_77))) (br 46 (br 72 s1_78 s1_79) (br 72 s1_80 s1_81))))))))))))))

private theorem goal1 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed1 c hn
  · intro x hx hb
    have he := redFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red2 : Nat := 0x5000000001000000000000000000

private theorem redFacts2 : ∀ x : Fin 218, Bit red2 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 72 := by
  dsimp only [Bit]
  decide +kernel

def blue2 : Nat := 0x2000000000000000000000000002082000000555500000000000000

private theorem blueFacts2 : ∀ x : Fin 218, Bit blue2 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_0 : C (0x5004400001000040000000000000,0x2000000000000000000000000002082000000555500000000000000) :=
  ck 13 "BGdKXFpWNPGkbZOTKsluLJyW4PKzw4O5YxxxnhzDaeDzG3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_1 : C (0x45000400001000040000000000000,0x2000000000000000000000000002086000000555500000000000000) :=
  ck 17 "5csspU48aTjjyUuZxLKeNjNlLHLPDpizkzG5jRmeVRzJvA9jTjNxWaZLhqbDYs7G5LGrF4ytFvE5J4czjMj8pjhtSs5BdnIbuS0rGf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_2 : C (0x5000400001000040040000000000,0x2000000000000000000000000042086000000555500000000000000) :=
  ck 16 "mK5TJy5LG8pZclmG4vGOTYnM4zHjPGTOSeMnGOcZOS8lnIeWco2MqPg9k0cvkbKS2U2xOLeUycspmspWUpeGzyOTk+VGsNlHynyNLkx42RWxlyOxXhqY3Jjw5JZ+MYl8o8Y5jHKcfhxpOTNxZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_3 : C (0x5000400001000040000000000000,0x2000000000000000000000000042086000000555500040000000000) :=
  ck 18 "LNMTmYdxYy4bOSnLMfJmNkxsXjMnksfKk5TZxqNMs5KxnKZyOM5WXjTMU3KNk0m4t5MNblRk3I8uTJmTPJjPKWk4cfKTji8oZ+JcOLk8mY5jeNHSONPKpY2ZKmeM15UsyycWcmmNM1jGhfiZ0nxmY0uS1yjpHlMZ2VOcobknYZ5H8ajMZnkxaeLGHjHxuSrJxjw6j4mLco1pHcHi8ZMZvjM0zGTjkvDbJozjZeSclqPJOcic45OcZaTZOFyXxZJs4nOMcyyyuMM6+LHKwtjxZlJ6ZciuTxaTZUtjZKbLyVlM5Kl/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_4 : C (0x5001400001000800040000000000,0x2000000000000000000000000002082000000555540000000000000) :=
  ck 12 "KtRY42NwzmlLFs5UaWfDjlk7FOMtji3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_5 : C (0x10000005000400001000800040000000000,0x2000000000000000000000000002083000000555540000000000000) :=
  ck 16 "M0lwdHmVG8TYcnjHkdTPI1o1Ys5clk04pceOLTxlMzOUzk0xpxrxqWKcbOUzLKxzlUbitPJjYxyPhsbkyeUmzKf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_6 : C (0x5000400001000800040000000000,0x2000000000000000000010000002083000000555540000000000000) :=
  ck 17 "NSljnFnJVjcZOMnyOSzjUzGvDJPlRPjG5VyTYnOThyxzCeXlMlbHkyypNyUzGeGyuUdF5MccnJsfDaSfGZ8pqUyuTUsky7kxVzSpZNZVsaVwxueMmPI2M8jpxZpPIxuyk5LOSxysvFh6WNPkrHGLlcjZw0ZeVSpypcS55LDzyk40q4nGncNlXypplWUzYxy2VGdMaVhnOXDZpjOHS8ZuSmxylWWSZ4jcsXjLyWWZcoueNUw5jyZNi3KVsk2W4cnSNkX3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_7 : C (0x5000400001008000040000000000,0x2000000000000000000000000002082000000555d40000000000000) :=
  ck 22 "BSZjw5kzOcYtjkceTko68ppZSzGy5GscWUzPC+TLMsTckrOcNY0rG4rVhzylj8aJrRZWXK5KZxlLZOGs2TLxpNXhjWcaY2fKTjmS5SsceMw2c8hZlynostWMo8aOcbi1DLlxmUuPFo+SypM8ZjcOcON5VGwxvFcuDylVOxbGWTYzibcljY7KStPKZOM1knG5LNjMmZp+JjyWY1cWyljjLkcnxVk40WcrOxqLZTxSqN42NMbi15UrGck7HkXJjyVHmPI5K48pnhyNyU4p5Q3xWOyNcpahdL8qWM44rLGyuSxbEfKPlSbSOMeU4ac/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_8 : C (0x5000400001080000040000000000,0x200000000000000000000000000208200000055dd40000000000000) :=
  ck 19 "RHKzlyccjcozjHHlRpPGrGR3KUzksp4bR8qLZeUVcqsmPKaPDjjSyXjLOXKSeOHLZWcmMdleHMqlnGjxTpT8kcrK5FrGy4bMeKGc5ypNlcJ06LyZHY3kjOUs5XHEZ6Mxp+LTEdi3Gco1jJ2NFZ+NJM/KOWUuRo8xqlYsxvFleVGxY8PKZVjUzi3Dk8oteKWcTyqfKHG4zWTMxjTnkpWxk6M3GM5lNypY1eRsbE6bP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_9 : C (0x5000400001020000040000000000,0x20000000000000000000000000020820000005ddd40000000000000) :=
  ck 17 "Sw5w5RuDdckfDZlcZyY4PMM25KmZyqaU3jSnM4xnMmVmcT8M44stkbRxh1bi2JxXLC5WeUpmLxjky8ZyGzPyox6VZScsanKWc4ysrRNY5xxOxmnKpLaU4z5UxzKcpsM6U7K8OOHhsXG2TUrDK5eVEa402cTo3DOWLPjMk5Gx8ozjlS3B7lVIzOTYvEuY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_10 : C (0x5000400001000000040000000000,0x20000000000000000000000000020820000005fdd40000000000000) :=
  ck 22 "DsmOHlkfDGXG42UqNxrPKljhcxsa41lRyZtizIc7JpuNHJ8ajM5NGbMWjyuS5MuU0yxsrKuMmPOTMsaOyp5RzjMsTllxbKVLxnJpaWLM8qhvjU0LxpyS7DHSpx5HZLyVHHjM5Gcq8ljG0xlrkca4sXJvJZThyZ5VJ4vkzSOmMmXD8Tk5Y0OTxo14zE5XGbixbKTxZ8oysXGp5UxsZeUw58VqOM5Uk8W5RxXOVGt5KGx8heRZs8jLphzcqpM2HeUaR2JsvKLllM5w5UqOUnyp40bkzJ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_11 : C (0x45000400001000000400000000000,0x2000000000000000000000000002082000000555540040000000000) :=
  ck 18 "ucPJnJyZlh1w2LHYxw/Dk6U4x8ZjY2HMnjJxuLLSfI4uTkbKZXcmHFtORnGfGMXJnjRXMWsaMuykc4z5SxyeM00vE5YmzZNJY8rkPGyWlzK4slxuJY2LYsfKNxmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_12 : C (0x5000400005000000400000000000,0x2000000000000000000000000042082000000555540040000000000) :=
  ck 22 "I4bOcHK8K5jJrhzjwY+U4sfKTYbVZRzMo2MceU5VS0sm8aOS6jLyozG5Rsyb40xPHGU8ZZU8onKXYxw8eNyh5OS5OJXeVLJnGZw5lktcOZhzip0i/kpZyOXDYzcjkuJx/FmTJ4bHTjZTMWmUy2cpo1ZicyXjPJTljYsviyNZYvGVxbJWTWVfKNKcG3lFjWNPjS0WXG4ynOSZxjyqNco5mMmrks8pjiy+Mpyo5jPKqMeJspvJk/DjmHRacmR4zL5MWbKXKZVmUvDMbmTspZ40ZxbJOnGOnkw7KxqU7GsZpf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_13 : C (0x5000400401000000400000000000,0x2000000000000000000000000042082000004555540040000000000) :=
  ck 15 "SWZOxY45ZHMw64csPJjcuMysabyYuZMx40dymVDybDnis4pxqVl8ZjWDbGyleKcyxmcjajcWN40h8o1ljirKxvGVHK3xlmVLJlpWUs5cWU+MpPHkZlxqPLKmZT4yyzE5XGcZY5Tiy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_14 : C (0x5000400001000000400000000000,0x2000000000000000000000000042082000404555540040000000000) :=
  ck 19 "BNKccZxWsZS8Zk42Rl8o0eVWR5MmZ4dJrwumRTmcmuI7KcsGt5D0yuRy5I9MNOl5JNylwuS2cjZcT4PDOzKWcajlyplSybJZV5jXkjcY8jM5HLHxo1k5HSMs5xuDsZzylZSPxpHGeTM45SyeLFnDzhw7Klw54xzHJ/IW5FWypPkyzGm5HDo0eM8VOMviyZcaHHXlGXFpZM3GPJiziNyj8o5OWOyZjWGuMm3iaycqk48lyk5I6cPpJy0YviVmNlYZ3GvDljMH4nOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_15 : C (0x5000400001000010000000000000,0x2000000000000000000000000002082000000555540440000000000) :=
  ck 19 "DjMZGz5DuZMjdLKjkrjw5TjXJVjfFVk2LGlxzixcV40jHnKsh3lLHDqMc0x5Qz4vKmZKtI5cvlUssZOR8aljVjJzKN8oayuHG0zxY2THjPlNIZ8pUzjMyPjLzw5OR4zG0N5TIzjjG8eSNwzx5Sw2M5LGYyb8Ypc2LRuHRabE5NfjMnJi1JuVMxqwtk/DjLHKxyxajxnhpcbylkazg2V3ypY42U0rOMyLw7GSzws4+LHKh4pxmyfGHjOUPjLPJU2WOI20Z4xbLD+FlZlNlyivC4j40i+MnksmacypM7yHKnZUnD5TMcmcs/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_16 : C (0x5000400001000001000000000000,0x2000000000000000000000000002082000000555550440000000000) :=
  ck 17 "1GysplNkw2ynjHjUrS5UseMmcZymNpyXGWUt8MyVV40VuHIXxHa5LGsThncpNlNi0+Rw6NOxpM5kfKOXyRWzIfhccNtjMyxOTOXLGyHOXI55RbDHPBy5OeHGdLKxWTOJ0a2R8ZUZeUzFso55Nh8lqLQ7inLlkdjJ0sfyplLiy4yZPMnJZpPklHyNxpPiTjizyS5jPGZYyzky/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_17 : C (0x5000400001000000000000000000,0x2000000000000000000000000002082000000555551440000000000) :=
  ck 18 "0sbGXFlVYydlMzlRyZTPxqMayuUpsW41FyquS0rGclk1wtjG+RY43Gh+RmZeSx8aZUy0ZY1qRpafFk43g2ZhstiyvKONjLRrOKlco2fBnqpXh0qyyojc4caLPjcjYsrhnGvClszhnLZSyyjcso/yUuF0rKnlGcm5HMcpOxmNw54shnR5UbyHLk0ysqriarJcpxnyk4XL5HJjxVgvHYy8ZZFrLhsvKqUo3FnksTJ8xpnkbMviG8xOUcvGqkseM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_18 : C (0x5010000001008004000000000000,0x2000000000000000000000000002082400000555500000000000000) :=
  ck 16 "TKsszI42LNjWTJ8HmUTy4pzkOY2nZTMyjLZTksvEeOcmYvyZM5UZ2HjMjbKaVLy5RyTyeLMpx8lVkw7Yx4tSZkvimU5w48mU8VnlDzJsnyZYcyuVSYbeK0sY3JlxjbjLGU1lcf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_19 : C (0x5010000001000204000000000000,0x200000000000000000000000000208240000055d500000000000000) :=
  ck 17 "M8WnGM4yj8pOWZZF2GPJ4NLzK42MycxinL8ow+NhvKmMcmXjMx4sXgvLGlw7yY4sbLGiZ3lGeLMsZOOXkcW8qVkay4sjsc4rUf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_20 : C (0x5010000001000804000000000000,0x200000000000000000000000000208240000055d700000000000000) :=
  ck 18 "Zw0p8Y040ucovJjM7Jo45NxlixsblRTOLOVPMqPkrLDYx3K8aaLHlGxlZ5B5ZOLTw2Y5y8lkmyltJNrFbxmY1HhtGyp4xk2XE8U2cmx8lllWRZ5UycxjTk+MyssVmXSZyZZixZ+JsjqU5TxpY+GY3KspON5GxTk2xmMeNf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_21 : C (0x5010000001080004000000000000,0x200000000000000000000000000208240000055df00000000000000) :=
  ck 17 "EsbIeU8MeOU5TkynKNcZOfJplTK5MqxS7GaWeUdKcjnEdyksuUuVjPxmYdksm4o5MquTxH4o8pleMHcqZsTWVhyfxitZNh0uSsTrKyamTPKWfJo2Nh2SycVpyOf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_22 : C (0x5010000001000004000000000000,0x20000000000000000000000000020824000005ddf00000000000000) :=
  ck 22 "2T1Jw7Ej7JNjSnmZUnKyaTnlUlrGZcmM5ymfKRXkZ4x2Ct2UbPFmYuTIznLi0sZyrlVUeUcVysjjpWxjlHHm4xsV5MZozOjw54qxsXIsPZTD8WwN2UXPlJnMZZxY48sNTyMzi5DbZRs4xnFyllymYyc8muSssOcY+NUaycbidFx8WozWLlTlGtkcXGZNymsmeKxsnGamcblMrJ40XykrZKznkbKZxxqmLcYbckrYc2LKcw2N8WeVJyyLaTGdlNxuIuWSncR5Y3DmLcZEnlxrjVSXLkeTMy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_23 : C (0x5014000001000040000000000000,0x2000000000000000000000000002082400000555504000000000000) :=
  ck 13 "Cw8VmVPJS2TRo7hxbJmXixvFkzk4zGXjMpsZbKWVnxmOUnI7LjLP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_24 : C (0x5010000001000040040000000000,0x2000000000000000000000000002086400000555504000000000000) :=
  ck 15 "CxrI4sWeNcapK2NlGcjPjTHDx4zyk5hsxm5kcfKjmNHjFbjRl4yc0orY8jbhyiucpT4lsXMVsXDvJk0tKyZmjNk2cZNnksWPSOeUco3Di2xjLTnGFzmLf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_25 : C (0x5010000001000040000000000000,0x2000000000000000000000000002086400000555504040000000000) :=
  ck 19 "HHFrA/JmZR0jco/IeF5MpZLxmWRzkx45RrJNx+JOhkvidDfA/GjHllLFq8ZjZOSteUpxjbErD5NlxZZOLHPDLKdJ5j5Ss0ZlPDnDNozfB5TZZLFw7kyZPHF4H5McovJiuScVmk/Dm5HGJ2xmK0ps5MxpxaPypR41yqG3lGzMmqyNhxXlh5ckysr8ojx41jS4yyTlNPDlY0s6SzeNLHKeUuSPBzlyjF5XKjKx8pZ5Rw5C2exZNic5DzxpsZUV41G/Foh+LWZJbKleMbJZlxjLHky5Flx+M1Jao0yp40+UrDbJmTPJRuLZKnyuTTMLyZZcpZorf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_26 : C (0x5010000001000000400000000000,0x2000000000000000000000000002082400000555544000000000000) :=
  ck 17 "BmTHxofJo5NyWOMxuGnJPkmPyoc5KWdkcaxnHyks8OLOUscPgeG8ZjSvKZZXiYx1l41F1GfFqZllUU7KitnGkc7GN4mzHGlcypnKZjlPJk4y4xsNsNZyq5MnFn4zKyWyWM8TjlyY6yHZY0syy8jRrjUblw2lOPC445SsbKuRayflNMsmZFuLPEaym6jPGosz5Mcxso7Ec5Y8jcM2VOZTMfKS2MePGRso3FZleUrMnZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_27 : C (0x5010000001000000040000000000,0x2000000000000000000000000002082400000555544400000000000) :=
  ck 19 "TUwcuw5ymcozXKmWU2MeMyq4ZnlFfBy5g5lzGzh0Wwm3h0lOTjxouZZUayc8Hi2Hcalk0bh/KWNKuWNMrGysNpGcvh0ZOZcOcpxHHnJW5MWbFpM5PJlkay2ZwdksuUR5ysLvlVMaORyfJTcOGfKOU4k9yZHJ5NMuUsxZ+VMLbDjqTLxpi8mmR8pVPjMZyY8sR5XDpNMTZy4srxpZjR4swuXkuMbxYy4eY3xWjHK5LD2LDZTMW8ZNuUpOlshuVyR40m5cNZk2DxT40r5I9Is7FY0bZxymTinZPGNw4ueTRpLHlw442VcpjG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_28 : C (0x5010000001000000000000000000,0x2000000000000000000000000002082400000555544440000000000) :=
  ck 17 "rRljZMbnKU7GHpHEzlXjSTyxrmNkM8eRWNzPDjI3iOLwfw2U4Pkw8H4cPKZng9KmNxY8lllktKfFOHY0eTRNvjTKZcZPDnJOVK4rHxosuNLjRz5SOkzyWNOJ08Y2M0qm3Jh0bkzQ7K8WVhtJVleUZyrlMytDvyjOVOVjk5I8cbhsU+TUmaYac8GXykrOVJsayl8ZpKysjeRss8oeTGXkPF43E2ZMceMzDY+D/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_29 : C (0x5004000401000000000000000000,0x2000000000000000000000000002092400000555500000000000000) :=
  ck 17 "FTKpZcLYsxp5cKN1kTOxmHZXI55LJzymJjdGzkzLwq4bMp5THGZHjycvGZgvSzk0yoZ3hjyay8alOOSmMxvg6a5EfCuNTkcsO+RcPDmk8Vh0uK/KVGcTol3krSeMV4yXjHGjlHmHXI5WcVacpWlNkm+FMNp4vKcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_30 : C (0x5000200401000000000000000000,0x2000000000000000000000000002096400000555500000000000000) :=
  ck 20 "SxltFYxuYw8Zj8pjjQ1bOJynk0M7JqLPGqeVSjxplXiVpcY3J5UcalyZyaK2Uy2cqZ8WI6w1jUyWXZTTRm4zxozrjSahthvGTOPKqOHjNKV+NJcqidiy3w0bK0uTLhyeRrDxnizFslymM4+MdYUdl0k5uDyWjcM5ljPxZHHinhnKh8rBnLMrmVK+NHGPMkuWUvCuK2i4dipzGmnHyTkseSpmTxjZ5R0RunG4TyyXJmTOfGRsmuNkx+SG0vInymY+M0ouTY8pyWVqVxcZlWSzKzLkseTyY1S6LUbMxpnkx8Zg8s5MzM5HM8qLLGn5VKlYWrk5yMp5WF0byOcaks4/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_31 : C (0x5008000401000000000000000000,0x2000000000000000000000000002096600000555500000000000000) :=
  ck 20 "Bxxpwy5HotEuLR5K3lkcxmuNNJpVxmZWLyOlLyaNhcnlOUmynKPhjyvhrNFXGeMpw41jjNkcx5G8pjHHyZWWWlN41UpM5xWK42KfyUuVKmM5lMryZ4sMzyw3JjeGh2MvFmyplZsG3CzlVNxY45yMyuMbSfirK0WeGWcYz8WHZSc6FnLk2MzFpPjZMbHLJcpcY2jKzLeTKnKmNnKkbWOMc8mSPTuUXGM7kLMWVPhwfS8oW1w42Nkn8TjTitJw0bJeyY+MkzyYuHeHFW0PiZ0nkPJjcv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_32 : C (0x5040000401000000000000000000,0x200000000000000000000000000209e600000555500000000000000) :=
  ck 14 "sVh5XGZG2Gw3xqWVlJ5D40ZxnkssZxjjixl5T5VKVi8qTpR4yctxjOfDYj1jIeG5yyOLlj5LI5yY3jScVnB45v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_33 : C (0x5000000401000000000000000000,0x20000000000000000000000000020de600000555500000000000000) :=
  ck 17 "McjxsjZRw6T8h5Y40xzyHoxs4bHLJTnxU44sbGPJ4PGcONk0fYWPKGZzjRr8jY2HTmSOXjMyaNZLGs8Msib5PCuVFvg3SyclJ8aObIuic+TGzKcZKeSNw3knPGONU4hvMUxlf4zKxpPIc5MdypjDeSxjhPLi3KZw58Zi5UnLI4teLLhsPLKxmGXF45+FY8cHkyS5eM4zxjjHodYnRjm4dOJTHPGmcofxlVDbGVo1L4xmVyj8Og+HMZ5RsqYt40NxnDjuRsXRYt/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_34 : C (0x5000000011000004000000000000,0x2000000000000000000000000002092400400555500000000000000) :=
  ck 19 "C0qXNE5nIsmZj5hj0jT5YOdQmbkc+DnQ6VxvI6o4cNuKsWfFinOSxczDlivE7jMPCyeWMT8OHFuU+UdJjD47JpsvGG4sPQ2mN5DsLyixnHlRvkM4fJajlTT4rKxcrCuVcsOKnGHryozFuWRpyZz5SLY3GKdzxaSeWUdFpNDy3DcplOMr5KcqPMONOLeRsY8XGeJycLhuU8kdlkr8jRuWVKYeeOJxseTSwtobTXjKN0pKo+xlkbnkXErjY3DYzjkXhdPDi2kdK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_35 : C (0x5000000011000000000000000000,0x2000000000000000000000000002092400400555504000000000000) :=
  ck 19 "EaG8XGi0zLyOWLxMeUqkY/xZYdjOMcW4cpyWOPGpHymWRl5Be41XkcHpyWG8GdG5jYsavJHaHg8PKyxnjLGNmPFsktnxlHjZFzi5MbMnL5VMZNlsaTLinGxk/EuUl8h4sst5RcHyjllDXyk2Rsr8VDk+MpeMzknKWPGpSjz5HJK6OTRtyUS/Ix/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_36 : C (0x5040010001000000000000000000,0x2000000000000000000000000002092400410555500000000000000) :=
  ck 15 "nJ0Yq6cWPJHo1lKw8Y8jl8kV5MnFsZjKPnlNHDnGjlOTG8oPjxXws6LDjcNOkN4zL8jpZViczhlzkslsqZw2YWdw8ZpeMHD48Nk8Nh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_37 : C (0x5001010001000004000000000000,0x20000000000000000000000000020d2400410555500000000000000) :=
  ck 16 "FGWyxWTcbKySzk5LyVjjKPYXI7ixnMpyWZeRnJnymHM5GjONeC5xZVleNHHyZLG5Ssq5OUyspZyWWUWzjOT4crJyTxll4synGHcvGWOSzlJuNLJyWeLMmXDjsaWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_38 : C (0x5001010001000000000000000000,0x20000000000000000000000000020d2400410555504000000000000) :=
  ck 17 "mMtylUq2WTUaT8pUlk3J5Rcj8Zo5KyceMZcm8Mw+ScU+NKeROKfGZLYY3MN/DkXkxxivissWZWU8K4zZ4nKONngeeRsnIcuPFTxjS5G+JkuzGlWPCczjcaNhz8podM4Z4dJnRjPkaZxU5JbxpTWY0bPDj4bJYrTxlZS8Oo+HQ5kw8bw2yaCecelcjjHKTuMccZ5ypMy4zPCrYzhrGM3E+FjyOxl/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_39 : C (0x5020010001000000000000000000,0x20000000000000000000000000020d3400410555500000000000000) :=
  ck 20 "tJho3yi3KOUtjPIuNDuRrGYXkpn8oxj4ynY1JqOXJjLLlRoc+Fyd5HMjsso4xdxmR3yi6kOl0x4XDycxjPkrixrJl5NDnMVlNjcklnK5UtyHOS04bF43kbJxmkvKnDmTkbi3hpk8alic05wyeNk0W43FHsodkzLpS+NMsNPGcWMPEzPnCzDjN5Jc8jkaNxjNnJ8qLS4cq4bGVzlGz8jGeHHkeMaZXjI8ozl5RnI2VVyYnh3ksZlyjh5PI1jkNn4zSXGZY0nyNi2PKjYtKfE5lK4nGnL4xjmTR2YTk18WK0Y4fkZ8qlVkc5RsPONJylZW/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_40 : C (0x5000210001000000000000000000,0x20000000000000000000000000020f3400410555500000000000000) :=
  ck 19 "UbZJ8pSVy5UcpfGZHkcnlDpPlTLyOZLNKmY3ijjxjbweMyeNTJsp5BvJUw6ci7pJxb4VxdFlxo3jKNYq41xpWcVZTuCsrzLGlWNTG8ZWZZpfKHaNkrKHths40caY2U3Gi3GVkrL5UZpS8pjLPJY1nKR5lXxZjMx5NJzk0pbKVxi+RqcqxZLSvkovGNOMceceHSKxseM+SyLmLcHYflRxqNmNhcnPGlSuNv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_41 : C (0x5000010001000000000000000000,0x20000000000000000000000000020f3600410555500000000000000) :=
  ck 19 "RTyK8Smcbk5ypZlLLFvGZRsO4xZeRG5eRvI2ZMZxbJxpWV4Z4zQ5jS8mljWPFjhvlMccWyVmOc4cxlmLTlPKWVKtKTeNKfKmhzw45SeVSxl5Sd4PLKjWjD5MXyR2K3GZkNmc5lOM8ZWh4ybDrjGyz40rB6MeKzxk40uRw+NHjHK5HKbDfGTlOWHSVkzx4zHQd4ctw6G2Y5TKnZRuSrZLHKfJLJNjyniycmTW41iXKTw3H41JPB6R3KljDyvGWTJeQ8HPFlWL5MWY08mUtOXylisy4PDsrkxpyZzGXxlkxxnlJ0y/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_42 : C (0x5000000081000000000000000000,0x2000000000000000000000000002092410410555500000000000000) :=
  ck 19 "DRpRnLPDpGnw6JOONyacaeC2VxsLHcZU+LQfyOI5ca4splcsNk1OjPGi8l5MlcOxZZlXlLGxqNhtxsppsKyzNlTshaczkR2djeGmcypUm7GxllmS4bUaOTsOeUzyY4nYss3xYyNtZJwbYxvjRnJo8qZ8RyeUnFnD4mVodHclFe5GOLyozblQ0tw6RpT/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_43 : C (0x5000000003000000000000000000,0x2000000000000000000000000002092410490555500000000000000) :=
  ck 17 "BHGnGaTlG0xnyjONZHONSpyl4Wh9JmsvDjQ3jQ6LHHuUws4zHl8irmYbE8eNTMlPMrDmC2blMZn5HKRx48ZZMzPI5LnJNLFseWMfC4eTmNHlDo35HNI1mXGT8iscNx5Uli24Y9LJlkfktBtyHlxqDeNuFscmsJsr4xysZmxOHR8MNtY2Usw2/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_44 : C (0x405000000001000000000000000000,0x2000000000000000000000000002092410492555500000000000000) :=
  ck 16 "xsnFPGlTGeSnjMZx5JyOR3FeTQ2SvyZkcp4bhymLmFc8LmWNGXYPPxpQ2ypXinHE6xqNsY2NS+NKZHh5PGinMs4lxmx4ss8OUbkfyOS0lplcbDOQ/idD4xi7KllcNleMbGVsPJThnkvKYfipYtkW8lNmLcNZf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_45 : C (0x10005000000001000000000000000000,0x2000000000000000000000000402092410492555500000000000000) :=
  ck 17 "FynKNhmjMy5y5TUR3yNIs8rkrMWk3GbJjsh8WNk41lLGfg3CzsR5V5camMy5LKyZLPijnOVKpy5I4y8ZmyjWQ48mzilsJ7K5DtFvDaNHk2RssfGjZHnEnjTlRp/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_46 : C (0x5000000001000000000000000000,0x2000000000000000000000010402092410492555500000000000000) :=
  ck 18 "JJ5itHk8ZnJcLZWijh9Y1cocuNizxk4W2UxnjNkY+MxsZysxjw043JjnCzHY+UzGyuLMsyM6Lwy4cdilnDLuMmxxl5SyfFOR5jLhYvKsZ4nFxHkxaZ+LKeT8YnR4x4cqeUyxuDNjTzlGyycZpR4z40sorLljStsGy5cak5JxaeM2TXkzJmcmi1TySc6Sy48OjMblk8VkuHaWcVqSrNg9kaz4qVzFslmlFuLlYbUtHjUdRlM43I48mZWrxZpkdmNJbLjJXymWYrjS5UmsjuLMsybyZUzjHHmScym/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed2 : ClosedState 218 (red2, blue2) :=
(br 94 (br 54 (br 98 s2_0 (br 114 s2_1 (br 42 s2_2 s2_3))) (br 42 (br 59 (br 96 s2_4 (br 136 s2_5 s2_6)) (br 63 s2_7 (br 67 s2_8 (br 65 s2_9 s2_10)))) (br 46 (br 114 s2_11 (br 74 s2_12 (br 82 s2_13 s2_14))) (br 52 s2_15 (br 48 s2_16 s2_17))))) (br 100 (br 50 (br 63 s2_18 (br 57 s2_19 (br 59 s2_20 (br 67 s2_21 s2_22)))) (br 54 (br 98 s2_23 (br 42 s2_24 s2_25)) (br 46 s2_26 (br 42 s2_27 s2_28)))) (br 82 (br 98 s2_29 (br 93 s2_30 (br 99 s2_31 (br 102 s2_32 s2_33)))) (br 76 (br 50 s2_34 s2_35) (br 88 (br 102 s2_36 (br 96 (br 50 s2_37 s2_38) (br 101 s2_39 (br 93 s2_40 s2_41)))) (br 79 s2_42 (br 73 s2_43 (br 118 s2_44 (br 124 s2_45 s2_46)))))))))

private theorem goal2 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed2 c hn
  · intro x hx hb
    have he := redFacts2 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts2 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red3 : Nat := 0x5000000010000000000000000000

private theorem redFacts3 : ∀ x : Fin 218, Bit red3 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 76 := by
  dsimp only [Bit]
  decide +kernel

def blue3 : Nat := 0x2000000000000000000000000002082000005555500000000000000

private theorem blueFacts3 : ∀ x : Fin 218, Bit blue3 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_0 : C (0x5000000010080040004000000000,0x2000000000000000000000000002082000005555500000000000000) :=
  ck 17 "MVbB6j0h5GvI5WMxuYzGw8lxmMs5OcOl7ExnMZWNxeMjw6ycqZeSzJitydxZizhzjE7JOeTGcZ5w4mXFjN4bYo2LZyoz4yZxh+LcpqLHlU4sm5OKc0Y/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_1 : C (0x5000000010080040000000000000,0x2000000000000000000000000002082000005555500004000000000) :=
  ck 18 "BHE43E5ZR1jGbyHh5TFYznixlk4zRsZPjcplY3ItY4z4ZxpxmTKPyLmFsa8TYrYmo8meGW3JMuL5NKcNnE5LmUlrKvGmOGtw0bis4cuSvxEruTRxk+FxeJjk2w5jxWVPFOGJ3Dbj4Zyyi8Z4yx4nHGch43GzyZk5liTnFcnkwesaZWNxnZRxaLsljpNRnyZk3KpSy7KOS5Ss5Y1RvJjYXYrRuYWcac+SxrJjYtjOMvJVThTZxZ8llWU7FpmHLiWnGdiyxkvL5TDHZi03LK5HGxrHJodHPDknLkzPJY4uVf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_2 : C (0x5040000010002040000000000000,0x20000000000000000000000000020820000055d5500000000000000) :=
  ck 15 "00rKTR8Yzh8Osplh40bkZw15C6dYjxzyaMsOx4yuVJjsrkxyNjZxpWXKfEZ4tjGyW4W3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_3 : C (0x5000000010002040000000000000,0x20000000000000000000000000020c20000055d5500000000000000) :=
  ck 22 "EnFqbGcmTPGllGnOZPDTaM8mWnKVZWTkyxmcaRdcayZZTuTNS5TGjOck43k0pmTcybDmyWqVjM5NS5MuMVp8mTMbZcmoysp4tG5N5VJZkdxqNLjcp5Q7QzjPEewuYfypUrK4qVnlMmLlZ4rFydJuMNlnI3Kjy8o2UzjMmlyOXixrG5MpmXHFmMvCO5Szi3iXLSxNotHxOWRtkrMyp5ScqzKXyhs5ZOM1xjMuVlcOYzjU2NSuRs+NRmMzxY1NPGpWVZXYsZ0mVOzDLOWcRc6N8IebkHuVTjDHcifHisuMjSvKmZxeK0aNzJm2VFsZYbRvGbGM6OVGs8pjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_4 : C (0x4005000000010008040000000000000,0x20000000000000000000000000020820000055d7500000000000000) :=
  ck 16 "DLHJji8U6ONmLGnMeR8lWG0N4srjD5Rxnw4s5SxbhcuRXwx5R4ObHxah4uM5Uxsv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_5 : C (0x45000000010008040000000000000,0x20000000000000000000000040020820000055d7500000000000000) :=
  ck 19 "MczItLJuScs4tJx8mMcp5LLTFo2OOMOlzOXKZcU5xWeLMdykZ5HMos/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_6 : C (0x5000000010008040000000000000,0x20000000000000000000000040420820000055d7500000000000000) :=
  ck 19 "BtJw5WNKXGNs8mVnJTjHGdKW4zY3JhxyzizxjZOVMPOSmcrjF1jGcxqWVHPI1p4V0eNGVLlxqNyvJHhnHlFy40pxsaeScys2TTlHJOcXGTR6Nxk7JMbmVNjPKZjGcXh5cZqWVnE5HKeRuPjGTzDljR8ljOTyT8GeTjThmwtjRs3kanlSY8Wco5yjYuK1g25LymWZMjl4zH5TMNk1ssY5jKti0eNYWzHyUa5i8ZPwPjlFqUy8OMceMadwltmXkj0mlZPI5xlSPk2EzxZePjFxkdOVh0zpT4zKyyjM+VVRk8aUvDWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_7 : C (0x5000000010200040000000000000,0x20000000000000000000000000020820000055df500000000000000) :=
  ck 19 "CymNcaJy5Zco1pMbPGpHhuTcqlg7iPOMmpWeVFxbizKTcmNouOVyTuUY8rLI05bB42NyZWYyy5NTFOyp2Rx3yVkeSuLJk5HxmPJjkvjScZjcOUuLiz8Q+k0s4ccnlD5VJtLFxXA+4axpxcWVnyZSbpNlJnJnMnLE2k+UNjysjmXLGg8fxaZjMy5ORtJsWbItyjodlKzZxablRWjR5WNxjnkdEzifGjZ1jGcjZyjqM8ZS5TljXkWnFsqcOM5yNh8mYzy4mTcHPJZjcpVZVWPw5TlGypVx5M5MV5Fk3Gw55LHGU8aHmWHZHG48i3KYzh/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_8 : C (0x5000000010000040000000000000,0x20000000000000000000000000020820000057df500000000000000) :=
  ck 20 "KyZZxxw6XJTGZeWZWJwfSNjPPEtJZc5Llhais2yNcjj4bDZfJONFuTTJZuVMOG3lTJWk8ZfGkWPKOXDnk0nlPJlQ2V5jODfE4ylzjOLOFzcmDcT41MymMzkvjSNcbHLFobJuTMrkb4PHGj4pY1LmcnDVicrw2ZM4ePlMY8ZjXFpTwbuMxxmnHMYzozS1Yw7JfBsuTDpjcm5PI5kzOUssy4crOVJqc4tE3KbJ4zMhnbizTyNjjUmcjXibGymUnPk0ZhzyTpjNzylh0uTLHRnK5NjYxcbf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_9 : C (0x5000000010202004000000000000,0x2000000000000000000000000002082000005555540000000000000) :=
  ck 15 "Gxhbkp2cXDjOOTVlUbHlKsm5TlJxqxkvw5jMxrlWPGZOUzMcxuMlp4sxtxmTG6G1K5Mpcq3"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_10 : C (0x5000000010002006000000000000,0x2000000000000000000000000002082000005755540000000000000) :=
  ck 17 "NKrMsqlOPGLVR3EaTxZynFmKeTnxpY1ji40nKzJjZOeVRxmN8mOTjSc5MyyxrjTRmXCfKcZYtYzxaj8jpMsyZWWcnFk3JjmNOXGLnisTDvJzhmVxmWc40ssllnJaG/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_11 : C (0x5000000010002004000400000000,0x2000000000000000000000000002082000005755542000000000000) :=
  ck 18 "g9sayyOLxZlU4xrjyWMpuNJHjmeJnKnDZlYr8WZMXGN4dLMM7GjWymW40PHKmZXKOVlOPG8Yy2WSPY3GaorlMmVM8caWXkymjxnJ8h5mNLlZMcZxlWuFisx3KZM2XjSyWxjnGjZlMs5OeMzhxv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_12 : C (0x5000000010002804000000000000,0x2000000000000000000000000002082000005755542000400000000) :=
  ck 19 "EbSjcOU8ZaYuNLHKvKM5ZZTMLbKcWySs45eLlTK0yXYszGqi8pcqVk/I2lhtkcLzJ40hzOcmjcm4yssaTcjjOVi8aS5yZWbjLMmbGfGWMcym0Piyw6LclcqWZ5NC8caZUt40bLLJ8YzhnHixxbE5uTSysrKZaf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_13 : C (0x5000000010002004000000000000,0x2000000000000000000000000002082000005755d42000400000000) :=
  ck 20 "BUSrcR3Kli0q2XDTTYnsVU1iuTaLZSrKWy4fGWTMyNk4teUmPDcj5SpysbGcmi15UqHTybGyuSqcbG40yVjnJnKU5kmyrjMk7mTFzGj3I5SnmMzNYbUfFTllSc0ZvKpaM41cmlmLK/KTMuMluRyZTjyU3kjxnkw8ysOLOQ9JuNymTspyOYueMzFynJmOPIzmM4zDmcp04spw/GOZHjPJmYbYmzyeK0pjVlR4p5XFY1ZTWMvJsJqcm47lKyjY8YeMp2K3Jlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_14 : C (0x4005000000010020004000000000000,0x2000000000000000000000000002082000005557540000000000000) :=
  ck 17 "EWYexGV6VKHkn8qi4dlHoLhvF4V0yclcSu8ORwzL4aOMZ88WORjNxyleMsZ8WlGceOUybGNypXjKNwnnJoj+DosrnKWNjTKqNzjZxOH4dP"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_15 : C (0x5000000410020004000000000000,0x2000000000000000000000004002082000005557540000000000000) :=
  ck 13 "CPJR9JmF3Fo5HhsXlyY5M4zLSOOE38LmLg418ocnjFsWzGY/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_16 : C (0x1000005000000010020004000000000000,0x2000000000000000000000004002082000405557540000000000000) :=
  ck 14 "DSpLcZR5cZOpSbxWY5SeOLUyjPhZTPweScsnw5oybif"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_17 : C (0x5000000010020014000000000000,0x2000000000000000000001004002082000405557540000000000000) :=
  ck 15 "lK5R48mrI5o2S5VOLG8WG6NlnI2Q3K2FccnMSs+UZxZWXyOWUTsnGcuMjxozjyo/KUZx5hyacqp5StJ5LQeOHf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_18 : C (0x400000005000000010020004000000000000,0x2000000000000000000001004002082000405557550000000000000) :=
  ck 17 "RxrDshtpPJjmTMsxosy5HkXHK8spZjPyUyyxsZL40pxlxjyM8NuE3MspjMvwuMeYbKPEdkbLeKnKXGsrjFossuV5NQ0uNmM08O8OjTSXFZOWRz5MlyNS8OOxknmPhypTxWaXGPk0qNpNcWnI/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_19 : C (0x5000000010020004000100000000,0x2000000000000000000401004002082000405557550000000000000) :=
  ck 17 "DY8OxxmXIeci44cy4xnJyphzlWXFlN8OR5UajyxeNWRsmymZ4zLLwrqVmWFxmysmVyZxllPlSxjONeJycnEeOV4Zw0fLKUzg68qco1Rz8SjbmSSeNseLQvKjPiqylKzjlS8WjcZNpTng7SxbDYtY1ix3FmlU4WnM5VPIHxjzjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_20 : C (0x5000000010020004000000000000,0x2000000000000000000401004002082000405557550000100000000) :=
  ck 17 "1I8Y43E5mUbKymxqsbyVkZ5TlMdOLJvFaHY2Q9RsbIuZnJcmLOZ8Zh4rLJXJdh4XPGONo4ccylZZKdjZUb5JsZcHlZG5cZk3ixxlcHZyylY8malLOUsc8pmnGUcnjY2U+UzGcOZynGjxZySZcZeMbJbYPJjfhZxrMZnGK2ymWjhbRyaxrcqVmYzKc4XLJnk0vEzizlM4nSnKyZqNlVnlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_21 : C (0x5000000010080204000000000000,0x2000000000000000000000000002082000005577540000000000000) :=
  ck 19 "FUqS8pOJuRnw5gdljck5xeKlxcONyNj4s8pkjzJzsjljOVRm4zlSllzGnKHPk0xLo0jXxSdnKljkrLrBnJrmdwsZ6TMyzijysm40yVk3DpTkzymmxZXlHNykp0ONY8Z41Q8uUyeKNOTJ8LpZsjf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_22 : C (0x5000000010080014000000000000,0x2000000000000000000000000002082000005577740000000000000) :=
  ck 12 "TFlcspPJZSZjLyNXyY40eHGceUspjyc8qRblTU43"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_23 : C (0x5000000010080004000000000000,0x2000000000000000000000000002082000005577750000000000000) :=
  ck 19 "GnDTlLciullmSnJl8JpVGblvJZRsPlOVGUvHjYaZMa5Nzw5pYsmypbjHHQ4+K1KY9ZFcVypbxlS2VFistj4Y8pOOUqx2GcbLKb41MrlLIs2OUpT4ysVJ1ljG8TuV5HFY8ORypnxmNjZiXONMo43xo5mOSXcVZLJy5UuNMcnGTrKfIzGM+kzDVbMWcpfyWlk05MynGcoy+NLSxnKllTKy5co2ZcPGY+VMyyxpqR3JWGUueTF8ZTpPjI3MlykXLlNizPJjeUnLSylWLU5OyZonJx5WS8qZJZWyS3JslljeSfGRyjM5VuKx5Nk1MZy/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_24 : C (0x5000000010200204000000000000,0x20000000000000000000000000020820000055f7540000000000000) :=
  ck 21 "HKZaM41i8OU45HiUpWysuWUs8qeM1GsmzGZUbw4vk0acTpMbsWcOsmOLfFE5PGeTjipM5FnDczxM0+MsjcqjnlI4y5eTFcqylcZWToO8XympTWNJcY1L5So3FsqouPjRnhpybyVpTONLOVHG0cmPktOE5ccv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_25 : C (0x5000000010200084000000000000,0x20000000000000000000000000020820000055f7740000000000000) :=
  ck 18 "xY8WJs5jxpWZSs42cVjZjylk1GuNlOYrLLxppGVcNuYyzFspeJdEs42MzylskWtwu8h4tY1HkpazGXkdFl0ZeMbyWYctkZoy8nFsjeTSWeMsaTlxLOVOeTMmZxoV2fEnkjw3GuUymOPykcuVLGU2M8mjbkxNxxjyU5xZl4ybHDyS5Y8uSY7JaTWTymTcaMvDZWVyS6VK/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_26 : C (0x5000000010200004000000000000,0x20000000000000000000000000020820000055f77c0000000000000) :=
  ck 18 "C8psqcF5YjyXjU41Gl5NTlMnGZR2lMvJeUyqXGyiy8ks/Fkyx4p408pD0m2LDnjLKU3xaTMy5YszKcqx5R5G0VeUqVxjZ4ymXJPDeTDYycbnDZyZKbk48lZZWfKlKs5JWlNZzklxzLlCrZxo5y4mpyyOOSvKXiyaXKyo/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_27 : C (0x5000000010800004000000000000,0x20000000000000000000000000020820000057f7540000000000000) :=
  ck 18 "BTBm45SpbZJnKceXGk2krOUy4zxpobmZk8YbHiyyx4dRTqeSrJZxbD8mZjUWS3ItnKbDxouZHY0ZysZy4x8S5Ydis+LJbKeGpsaOJ8GtnFjcWaUcw54qPFbONWMxy5JxbOTN5UxacYrZyYxtmZNSTcmdxqWTOJ5PFVk4yybyNNLlFniZneVE5Zxw44lji/JTol4x2TjNlVNyG8WlZS0pnlWLSxVmyxmVjeKxsnF5S/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_28 : C (0x5000000010000004000000000000,0x2000000000000000000000000002082000005ff7540000000000000) :=
  ck 18 "Ko8PI2jHZQ5cp8o0zjRxWymeFzlKyscmp4xPTjMNmeNVPJpWVVlOSyW5SsmyuReMxsrlLMbK4sNmZXScrFmZ8ljZHMrjMw6U5pRucWZSsx4c5lLLStPhsNPlI7ypkac4WXLMzlTOVSyzJlNYtv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_29 : C (0x5000000010020000400000000000,0x2000000000000000000000000002082000005555544000000000000) :=
  ck 19 "DHKZMvJh6WHXLDlZHhctisc8mSng3Izisxnw2ZKfk0xljMXh+MqNlizyhZ5yovyZho3GxOHOeLRpyaNksa8mljMw58jlG5M+TDpOTUeRnw5Pk1SORbZM8mODeNLxrxYtZLSl40pjZlyOofjNTGsssjmsJXpslOnkkT8VxZjmXLlVTKaMvG8WTLYzKxZyTPIuUeFcrxPiXKWM42TYxXxspmYNn40Yd0ZibHY8jHsG4r5McaOcmPMWS+MZY8OymMs5NynJjXGLfDG2KuMcsUruUypxpyeMcYOXM5hjvhcjh3kqMrxjYdhdySrmPkOsxjsWWTi6NjUc/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_30 : C (0x5000000010080000400000000000,0x2000000000000000000000000002082000005575544000000000000) :=
  ck 17 "KyXKk1ktYblVSauTLMqseLJmNjyfI2h2lLMs4tLGeMbMaNxlhu8mY4djcTiq5WZQ7E42U55SsqVOUbyjy5TRsbLknI5xhybjJZ4rjSrxoq2M+K1FOZTis3GjcsonlOfDY2UzGO5VRmORpcZvGivGOOMbjeFcTDecpXJVnYk6aUzxjylmcaWMfjGxsyWMcuRpy2wxcXjI3LJl5MzJ8v"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_31 : C (0x5000000010808000400000000000,0x20000000000000000000000000020820000055f5544000000000000) :=
  ck 19 "C1DB5ayzhtRuSrRjxbyM4riXLozZNOXKkbKeLGjyLHmXlRlyWN4zMxpxqXKkb8ZSnhxlnF4py8qDmyZzJmXJ4tSp4TnGWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_32 : C (0x5000000010008000400000000000,0x2000000000000000000000000002082000005df5544000000000000) :=
  ck 21 "UWmXJlw6OSnZMWXGeKYuNZU8mLZch46N4ypsbJZyLY08qSuNxY07GjnknKVjZM9xlmNOYzNWRyjlfGaU4uMlceNhnKWuU8ZU2NHTlUo3kw8WZZY6cUdnGYbOZGxfw5ZYnKeNjMZPks5MOceMxW5Mpsa4W0yPKR0qzKNuyOOU8pk0fGZWSOxNy4yc+SLcjZsapLyJynspovlMZmY3GZnGlkzcsZp8Y5OG0qsj5ZKVxpxTobLsmNpPGHeVMzKjZyzjUnI3GVsaspZHZxqWXI5ONZM/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_33 : C (0x5000000010200000400000000000,0x20000000000000000000000000020820000055fd544000000000000) :=
  ck 18 "EsWPGsk5OcOYrJyk7xWljLDsbjHPGTk1MbjGynJ5HcWLpjKJ8myljisbxlmkzxmNjxjY1lNSuHRvhzKLcZyo0uVXFZjR+MxsWU2cTxnGlxlYmyj5UacM54y8qVMypsenkXMaUuxjpWNKyl8oXyZWeRpTnMY48qZizHKy5TKXK5O8YxrG5ZYxR+C3MeRxHlkdLkxrlPKZ4WcYujYnnKWPkxbGNyZodg+Y2OPJpZY3GZj4xaS8h5HWUxvHE2f"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_34 : C (0x5000000010000000400000000000,0x20000000000000000000000000020820000057fd544000000000000) :=
  ck 17 "BLSalnSrGaU0Y3i3IcpwZ7irjLLylY0y4xTLh8qlKX4as3KQbyMvjS5G4so2ZLMO3KlTcpZpY1KdwxeG2YcbPizKL8Sy4tOUOTjPIzivOUsuLBvjKcPDxWjO5NMyG0leZNRTkm8ZvDTi2krHHRlabxph4bjLxkc40yW8aUcmcWnJnisxnMbhxzkHx/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_35 : C (0x5000000010008010004000000000,0x2000000000000000000000000002082000005555544400000000000) :=
  ck 20 "NJypZPGZZS8mMS6yaxlxnkxjXHGPDnHlGWdOUmyysZcY/Gpizkw1kbcG+MnSnRuU0a3KTqWTKPMphuYo050+KLZHxjOVyT5GnDlTyL8Y5aVS5XGaODxnhcmf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_36 : C (0x5000000010000010004000000000,0x200000000000000000000000000208200000555d544400000000000) :=
  ck 17 "BRxjwdZcZTnGMj4pcVzJleHE8cZlYbcplnixzLI5lOMvJmWOUuTTLkbyZTG8qTlN8mTYbOD1R5LOTLJNlGyNOPnJbkRvGplsNHsmXyWZjlSyZcPk5UH4jxaY7FLixZ5SV3Dhzi3hpjXGLOU8S5LPlK8WYVxq4xuVGVymWmMvKZU55MrDxYm2WMti08uMWdKw5XJlNmPDaLYs4bHGl7Jka41ozSfiZOyZxmbDZS5kzPJG0/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_37 : C (0x5000000050000010000000000000,0x2000000000000000000000000002082000005555544404000000000) :=
  ck 15 "EWxcZxoHvIY9lyOkuKm5LjHcqmMy5F4syY4tF+I2jPKjYvhjOxWG1nJ8aaZFnZio+MsNsY1jR8R2NyPw41R5Sjxxp4x1TGxMeOZLxuVRsaMpxuMc8imPw5qlLFxlxm/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_38 : C (0x5000000410000010000000000000,0x2000000000000000000000000002082000045555544404000000000) :=
  ck 19 "DFsXRjxTjyRuYcdh8D0rlk5S4zDw8o3yVjLHhOcbHJk55UPMqGcvlLw6YtlR5JpcxZXyOZG6RyczyNjGaNPicKs+Rtxjpkzh1E5swebFSZj6UpvhdHLGD1yZMu4cqcsmZnE2TcmHovFYbOMY6bk4XXKZN4yynLMqOWR/DGsOy4xcpnIPNE3pVPg9RitllG8NyeJUuNHxmhPch8mlf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_39 : C (0x5000000010000010000000000000,0x2000000000000000000000000002082000445555544404000000000) :=
  ck 21 "DMahyucmSvGZU4s8VTJ40q5Txop4cxj41iM7Fsll8MnOUnDuHMqw6NfIy2MVjnGlyD6PGTJ4fjDmZjyjVHD3GZYxzkbJx8pmJ5jHFpfjKcZzGjTpTcmlT4Yl5yaZXJsZWK07JOTxmNi0bZMeTSy5SycmcpnFnkZdGkncY5OQ8XD5L8VSxeUcllHynPyLLpRcxsY85Ykzy5TEZzxizOMrxF7KZMTnsiuGUfLjR7GxOHReOFmz5UxpwseThxyq5TxkbaMsaryHLlkzOMOspxVbyNh2WKlXMPGXKTsuMmdkZxsXJyjljuM8pNK5VhzsjGPLlMynJeVLDosr2Nf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_40 : C (0x5000000010000000004000000000,0x2000000000000000000000000002082000005555554400000000000) :=
  ck 17 "caOccOOMcbG4sZ8otlS2TNibLwspsaPmMoePGNzhZU5cbw5KL5Ths8NYyuFyxrLGWOXjHHFo8aN8OR4ZY8VyqnjFLjkfFOksvitTKapcpsMz5RxTYfyNoyS5XlRsri4csltjSWWTMeLSfIN6M3GZJnlVK+VI3KNHllylkzlJ+LMYnvFY5heR2NHiWeRnDONyk3jHKTcF2NlSnxlg5yNXLH4ZsVmcZZjZOLTLyaONHk0XxlmNGPjMbG5G2VDnDxbxZUuZMbI2o3jUz4xnHJpzDk3GOSnYnf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_41 : C (0x5000000410000000000004000000,0x2000000000000000000000000002082000005555554404000000000) :=
  ck 19 "BMayo8ZPGZlkcZnKnySaZ5jWTLLlMbLkxnLjM0M5eQuVyOcKbhc4xvGWXJZ5UrJY4tKxryYvGorYrZT8aTlJcpniy5NRzZUpjjcmWXjLMZxp4ysdjGPG5HRmclnxNjKJyvDnlLRsmcTpS3lMcyuNSysk5cWOWf"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_42 : C (0x5000000410000000000000000000,0x2000000000000000000000000002082000005555554404004000000) :=
  ck 17 "jpPJsWY5TFsleLJwfGlfFaOVDyeGk+I/IdYy4sqbjU0mzlLDxmk4z5NLJYxzPKspitxWTY/Ix4x2KbLFK8eMsj4ylmEVz4fGUdKp5NXKZKHyml5VFnMM7lTGnJn8NkeHDjcHk8lRuJuORmfkxk3MaiuxpNJzjYr4nJUzhvGR2HKObjLyOWRslbJp5LOB8RrZ/"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s3_43 : C (0x5000000010000000000000000000,0x2000000000000000000000000002082000405555554404000000000) :=
  ck 19 "Is8jyLGPcqMeM5TSnxh5YeWNS5JsOVsj8RPLiZzjGcmM5eUsMxbsjmjmHlNfE2K5OMblSitxjeSNjOMzyZTZPKaHLGeGcTjeS+DczFZTxmRsrmFbZNlJlnHhx+THEzFnkfDaM5KL3E0cktZPOLMnxpLOkLxzjGtlGsbDpxllMbirLk3hypsqXF/JZMxyHeMPUY2o8rjDccZmHeVJ0obyG4ncKbo+TG4ypXUhzeJylUtHyjZxOOS1GqM8HjcL8ak2SzlG0c5DkrcpjWXJRynw1mTy8K0O5U5NicrKeHKj5ZKsmPI8ryqZMqT4tLuRspcqVxjcYeJw58i4Z8mMrv"

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed3 : ClosedState 218 (red3, blue3) :=
(br 54 (br 67 (br 38 s3_0 s3_1) (br 61 (br 102 s3_2 s3_3) (br 63 (br 122 s3_4 (br 114 s3_5 s3_6)) (br 69 s3_7 s3_8)))) (br 50 (br 61 (br 69 s3_9 (br 49 s3_10 (br 34 s3_11 (br 59 s3_12 s3_13)))) (br 65 (br 122 s3_14 (br 82 s3_15 (br 132 s3_16 (br 52 s3_17 (br 142 s3_18 (br 32 s3_19 s3_20)))))) (br 67 (br 57 s3_21 (br 52 s3_22 s3_23)) (br 69 (br 57 s3_24 (br 55 s3_25 s3_26)) (br 71 s3_27 s3_28))))) (br 46 (br 65 s3_29 (br 67 s3_30 (br 63 (br 71 s3_31 s3_32) (br 69 s3_33 s3_34)))) (br 52 (br 38 (br 63 s3_35 s3_36) (br 78 s3_37 (br 82 s3_38 s3_39))) (br 38 s3_40 (br 82 (br 26 s3_41 s3_42) s3_43))))))

private theorem goal3 (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = true)
    : Goal 218 c := by
  by_contra hn
  apply closed3 c hn
  · intro x hx hb
    have he := redFacts3 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts3 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


end P4
private theorem proof4 : OMA.W315P110Partition.H4 := by
  intro c e108 e110 e97 e103 e109 e217 hcase
  rcases hcase with case0 | case1 | case2 | case3
  · rcases case0 with ⟨x56, x58, x60, x62, x64, x66⟩
    exact OMA.W315FirstRed.P4.goal0 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66
  · rcases case1 with ⟨x56, x58, x60, x62, x64, x66, x68, x70⟩
    exact OMA.W315FirstRed.P4.goal1 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70
  · rcases case2 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72⟩
    exact OMA.W315FirstRed.P4.goal2 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72
  · rcases case3 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76⟩
    exact OMA.W315FirstRed.P4.goal3 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 :=
  OMA.W315P110Partition.main OMA.W315FirstRed.proof1 OMA.W315FirstRed.proof2
    OMA.W315FirstRed.proof3 OMA.W315FirstRed.proof4
