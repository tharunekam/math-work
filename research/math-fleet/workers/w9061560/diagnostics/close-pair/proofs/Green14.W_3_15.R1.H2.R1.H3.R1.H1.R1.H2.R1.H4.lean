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
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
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
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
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

private def spreadStages (gap : Nat) : List (Nat × Nat) :=
  [128,64,32,16,8,4,2,1].map fun k =>
    ((gap-1)*k, ((1 <<< k)-1) * (((1 <<< (gap*256))-1) / ((1 <<< (gap*k))-1)))

private def spreadBoard (st : List (Nat × Nat)) (x : Nat) : Nat :=
  st.foldl (fun a p => (a ||| (a <<< p.1)) &&& p.2) x

private abbrev NearWindow := Fin 15 × Nat × Nat × Nat

private def nearWindows : List NearWindow := [
    (0, 0x111111111111111, 56, 0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (1, 0x10101010101010101010101010101, 112, 0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (2, 0x1001001001001001001001001001001001001001001, 168, 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (3, 0x100010001000100010001000100010001000100010001000100010001, 224, 0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (4, 0x10000100001000010000100001000010000100001000010000100001000010000100001, 280, 0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (5, 0x1000001000001000001000001000001000001000001000001000001000001000001000001000001000001, 336, 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (6, 0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001, 392, 0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (7, 0x10000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001, 448, 0x1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (8, 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001, 504, 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (9, 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001, 560, 0x111111111111111111111111111111111111111111111111111111111111111111111111111111),
    (10, 0x10000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001, 616, 0x1111111111111111111111111111111111111111111111111111111111111111),
    (11, 0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001, 672, 0x11111111111111111111111111111111111111111111111111),
    (12, 0x100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001, 728, 0x111111111111111111111111111111111111),
    (13, 0x10000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001, 784, 0x1111111111111111111111),
    (14, 0x1000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001, 840, 0x11111111)]

private def canForceRed (r4 b4 : Nat) (w : NearWindow) : Bool :=
  let red := (r4 * w.2.1) >>> w.2.2.1
  let blue := (b4 * w.2.1) >>> w.2.2.1
  let blocked := red ||| (red >>> 1) ||| (red >>> 2) ||| (red >>> 3)
  let starts := w.2.2.2 &&& (blue >>> 1) &&& (blue >>> 2) &&& (blue >>> 3)
  (starts ^^^ (starts &&& blocked)) != 0

private def chooseRed (m b : Nat) (use : NearWindow → Bool) : List NearWindow → Nat → Nat
  | [], acc => acc
  | w :: ws, acc =>
    if (acc &&& b) != 0 then acc
    else chooseRed m b use ws (if use w then acc ||| force15 m (w.1.val+1) b else acc)

private theorem chooseRed_ok {c : Nat → Bool} (hn : ¬ Goal 218 c) {b : Nat}
    (hmb : Masked 218 0 b) (fb : Fact 218 c false 0 b) (use : NearWindow → Bool) :
    ∀ (ws : List NearWindow) (acc : Nat), Fact 218 c true 0 acc →
      Fact 218 c true 0 (chooseRed (low 218) b use ws acc)
  | [], _, ha => ha
  | w :: ws, acc, ha => by
    simp only [chooseRed]
    split
    · exact ha
    · apply chooseRed_ok hn hmb fb use ws
      split
      · exact fact_or ha (force15_sound (g := 0) (by decide) (by decide) hn
          (Nat.zero_lt_succ _) w.1.isLt hmb fb)
      · exact ha

private def filteredReds (m r b : Nat) : Nat :=
  let stages := spreadStages 4
  chooseRed m b (canForceRed (spreadBoard stages r) (spreadBoard stages b)) nearWindows r

private def sparseStep (s : Nat × Nat) : Nat × Nat :=
  let m := low 218
  let b := Nat.land (blueFromReds (redCoordinates s.1) s.2) m
  let r := Nat.land (filteredReds m s.1 b) m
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
  have fr' : Fact 218 c true 0 (Nat.land (filteredReds m s.1 b) m) :=
    fact_and_left (chooseRed_ok hn hmb fb' _ nearWindows s.1 fr)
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

private def pairStarts (r4 b4 u4 : Nat) (w : NearWindow) : Nat :=
  let blue := (b4 * w.2.1) >>> w.2.2.1
  let possible := w.2.2.2 &&& blue &&& (blue >>> 2) &&& (blue >>> 3)
  let starts := possible ^^^ (possible &&& (blue >>> 1))
  if starts = 0 then 0 else
    let red := (r4 * w.2.1) >>> w.2.2.1
    let blocked := red ||| (red >>> 1) ||| (red >>> 2) ||| (red >>> 3)
    let good := starts ^^^ (starts &&& blocked)
    if good = 0 then 0 else
      let cover := good * w.2.1
      u4 &&& (cover ||| (cover >>> 1) ||| (cover >>> 2) ||| (cover >>> 3))

private def firstPairBit (r4 b4 u4 least : Nat) : List NearWindow → Nat → Nat
  | [], best => best
  | w :: ws, best =>
    if best = least then best else
      let union := best ||| pairStarts r4 b4 u4 w
      firstPairBit r4 b4 u4 least ws (union - (union &&& (union-1)))

private def pairPoint (s : Nat × Nat) : Nat :=
  let st := spreadStages 4
  let r4 := spreadBoard st s.1
  let b4 := spreadBoard st s.2
  let u := (low 218) ^^^ (s.1 ||| s.2)
  let u4 := 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 ^^^ (r4 ||| b4)
  let bit := firstPairBit r4 b4 u4 (u4 - (u4 &&& (u4-1))) nearWindows 0
  if bit = 0 then (u - (u &&& (u-1))).log2 else bit.log2 / 4

private def scalar : Nat → (Nat × Nat) → Bool
  | 0, s => scalarClash (cutRounds 7 (clipped s))
  | k + 1, s =>
    let t := cutRounds (if k = 5 then 4 else 2) (clipped s)
    if scalarClash t then true
    else
      let p := pairPoint t
      let bit := Nat.shiftLeft 1 p
      scalar k (Nat.lor t.1 bit, t.2) && scalar k (t.1, Nat.lor t.2 bit)

private theorem scalar_sound : ∀ (k : Nat) (s : Nat × Nat),
    scalar k s = true → ClosedState 218 s
  | 0, _, h => liftCut (n := 7) (scalarClash_sound h)
  | k + 1, s, h => by
    let t := cutRounds (if k = 5 then 4 else 2) (clipped s)
    let p := pairPoint t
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

private theorem ck (k code : Nat) {s : Nat × Nat}
    (h : (inferredTree k code s).1 = true := by decide +kernel) :
    ClosedState 218 s := inferredTree_sound k _ s h

private def follow : Nat → (Nat × Nat) → Nat → (Nat × Nat)
  | 0, s, _ => s
  | k+1, s, code =>
    if code = 1 then s
    else
      let bit := 1 <<< (code &&& 255)
      let t := if code.testBit 8 then (s.1 ||| bit, s.2) else (s.1, s.2 ||| bit)
      follow k t (code >>> 9)

namespace P1
def red0 : Nat := 0x5000000000000100000000000000

private theorem redFacts0 : ∀ x : Fin 218, Bit red0 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 56 := by
  dsimp only [Bit]
  decide +kernel

def blue0 : Nat := 0x2000000000000000000000000002082000000000000000000000000

private theorem blueFacts0 : ∀ x : Fin 218, Bit blue0 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private abbrev T0 (z : Nat) := C (follow 16 (red0, blue0) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_0 : T0 0xd32bd3e ∧ T0 0x1aa132bd3e :=
  ⟨ck 17 0xe6365986729e4751f258e5728b9989d945c36d8cc7c2e589b2a9b952329dc4b8cd1b70f918f38b0db18fc90af8a33e386ac98b371a61c6f19361e5172593cf8a71c663c664cf8a6752af18b361d8d26c63cac6636279952e2d9272b1e333e532c93c98de29727c8e2e61ccb8ccc986d8cf8ca5cc54f26c61e85b8d1677298ce19d99378b31acf, ck 18 0x134b19a3664ad3257691f0cd91e329c8f32c6e52cac8e5ca3b929c66c5d1a70f18b93c8cba4cfc4e4e64ae34c6c966e5258ee4728e5656565c59f2a89b871794cac98db2b8731539719b93326c95998cf196b8a1e5c7caa4794e46d89b38cce533270df0e91caccc8ce9665e51c59636358cad8d72972a8cf94cb1ca9b28e1f8729c56659172e3ca66365c792b26b0da71b16472d8dc99958bc69f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_1 : T0 0x6b54d2a132bd3e ∧ T0 0x4b54d2a132bd3e :=
  ⟨ck 18 0x3331b2742da2dc1d38d71a629d9532763513b651d327c4e4c98f86c98cbce530ec5ce551cc98df268b89b36363331a4e788bc78acb1c9b8b3199729386bf28e54c9a966e0e4f15cb951b8ce1d34d2c96332c6e2ccb954af266954aacb15f18f89c58b38ccf28db2a8f18c9b3e4c63a47c6b1a5e531b2971664b713c69f, ck 19 0x72c8c3caae171dc8e56559945adc7298d8ce326e463ca58f30d879647786b41e78725f0cb3931959e546a4e539b1f1a8ab507c9995e52b52cd950dc8ecaa6666718e8ce2d653c38ba34f298738cf8cc8db29634e72666a1c99bc98e6346e53278d47327c3994fc8b18dc68e3c3b95325619cf299c63f13398c6e5287337195996c4a78d32a78b2b3e51cac437b390f23316e1f19f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_2 : T0 0x6944d2a132bd3e ∧ T0 0xd44944d2a132bd3e :=
  ⟨ck 19 0x2ad30e34ae3acaa92af1a938d8e45b2a2dd24f8d24f291e4cf38cca68556caf232e671a879473f2963a6651ca99c3936c8ee271686de4698e37c9658b94cc6e50ed1a1e3e1cb46f24e63338728d98dcac64e939729a5678d3331a363c32db193b88f18d8b594f1394e71a6359e2d19b2c6c8e35ca59594ec92e592e34f8c5cac59c68f16a3395c52ce34b8ccce4b47e51ca627383b2f2668ce527656559297c364e4cacb94ca7c932ce4cb9352b933c5f, ck 23 0x25c8d3c6c4e64ad7236534e1956c7652cc78d4b8cd1a71ae30e27e345363333c1b8786de1d29571365b0ce631fc991ce274e332ab2999671671f158d6562b3635319c39764b2b19b05af39459d139f19654d8b32e199ca7871c4e5ca8d79525c9ac8ce660ef2aae334ab239a36714795c398acf258e4ef0ce4e1e29c73a346a962d619e31f07ab11b8f8c8cf4668cb87719729e4672b1c1b9393c58dcb83b273870ce58dc68e33f268a78cca53a796552ab2721bc3e48c774ac5a51cf18ae6972c36556ca1d4b3b8c66333c8e538b1b93c698d0fe32b1ca9b25f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_3 : T0 0x944944d2a132bd3e ∧ T0 0x1ac590bd3e :=
  ⟨ck 20 0x1b21e2c66797234a636dc9197965338738cc5ccbc688cece4789b391a5c593caa52e8de4a52f8d18e4cf19654e4ce1b61b3caa598b49e1732cca3fca54cd6392c7862f263e1ca38d386d18e65dca972567295393ae31c746465ce1ce4d4dc66654a78cf9272965c1ce57256561b1c6e4d3930d6cb2f232ca72e591ce3e18e8d23637c699657146c678675c658b793235968d4bc39457a4d2c6f295968b4e3794b13366533ca98ba54e5ca94e562d9392b26f22d3a1d3a34ce4d2b3172bf, ck 18 0x793ca9c9a9372a0ed8a9c78ac69c333ac2ce358d94b3e2cac8ec56744b876e4a6d2ac4ae7c665365871b15b194de4e4787273166371aa8bcaa3e2753193c9978c1e66c38e649f1994ae2d3c1ebc98d26e54ac3678cc9a8e59c5ca678d1986cbc662dc693a2b1b2e459c665fc8789e9c66315729ae46d1b94663738d2599714e2c967e43d0e5b2994e363e24f47319f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_4 : T0 0x3542c590bd3e ∧ T0 0x2542c590bd3e :=
  ⟨ck 18 0xb30cf28d4b2726784eca62f265b932656cb0d9959e52c4e6b32338ce55f28c633b38c9e36538c9ca9cf1683965d964ae2c7164f8b25959cca5a51b6331bf0cb92d2e1c784f0f264d8d7299e16ca66e0f2a98b64cd2f1a5546e3e1ac6956729999364d6331b29f259a469b94a672c963f23392acae5339c8e5b949c99c696ca63991cf147398dca3393f2649ce632670e3647c63a3ca5b16398b86f88e8d9372e2746ca597323635c33998f1a728d532f951b2a719c36f1992cb0f1a8ee3157463b83c65955c7268b790d972a8b6c5c569f, ck 20 0x29b1d2992ce594cf19672571a32e353c8b9caa2ce0ce655c8e70cee1d1accf2898d70b8cf91a7194cce2f1a6c60f98c5f16963c68678ccf94ac53c6526dc5a52e537ca272b29c6c39caa72968d8d4f299938dc4e8b32f0a6cb99659529ce4f8c7256971954e3a5395467933c8b4e193cf92b1671599c93336497364b92f28c6e3954aa79c94e38a762dc699995923b9e46c998f18e70db18679276532dc66583c9e2fc6a1b1ace31c3e50f268f2566c63e0d3c657931b0f0d0f94d8d2b266ca9559f86b07c68e52f0e335899ce3729a5678639c61e1e43f0ae4acca4e53e2acb27c9a171df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_5 : T0 0x33aac190bd3e ∧ T0 0x6943aac190bd3e :=
  ⟨ck 21 0x31a8f286b66538b651399e263cd2b952b94b498f26359ca63bca5662d8cd1e32b1a5c9b94cb48de26ca72b169b8cb0e95c67c388ee2a72a5e34ae552c9c98c6e2e5e12e574958f450f6347e1b073a57194b91c7e323a72c6c7198fc9666278b63934729719e3519ce0ce8f4598b6c2d96790cf2998f22b6c58794dc362b3f0e38732b26391f61639c970e9e498f1a6c658de32b515c94b58cbca3672954f19f23331b25938f25996e32d299a3e26c66c6a9f, ck 18 0xd2729c6345b64bc96558d1b19f19591b272e8ca67c9a49b2e1ab70cb9651b8b70e8e4c6e31ce54d17c9a8ce2c3657138e791b349b234e59ca58f298ce4d94d788e70d8dc63b1b93719938e1b98d9498f24e1f8ce26d294e595f23658cb8b6648ec9b16ca331bb8d2a7171963474e5362752f91b32b13970e7258c7e2ad2cb1b48d646ce8df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_6 : T0 0xd68943aac190bd3e ∧ T0 0x1bd168943aac190bd3e :=
  ⟨ck 18 0x2b1949dc8ce72a39a54e46b31bc3939479c9635b2996271a2f46934e336593707979322d9e4d27270e2b339c658b695f0ae1b9472363ca2cdb88f38d465c39636c6a4b37c0f0e596e28d7c926731ab96362cacb49c4db159e3165c3b15963378995c6636f, ck 20 0x530d94d8ad8acd1c52ee31c71a5d93c69a3631738c95c9e4d1d29c7943f28e52c567c654f199560cbb19b9461b5ca98f243e1bc3627e19c69629bc69e23670d178b723f2636586cb1b98c69c4e4cb8d572694bc3664be344b8b67192ce4f8cb0ce1cf169589d89be49c5996718b97c8a7364ae289f2cc9e2d0e19dc8d8cb97928f18f1b8a3ca668e58cf0da4e2d85df1632e16716e31caa8f0e8f90bca33971969c9978d472d268c78b1f8aca8dc8e72363f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_7 : T0 0x645823d168943aac190bd3e ∧ T0 0x445823d168943aac190bd3e :=
  ⟨ck 15 0xcc7199a933927c55963325bc994e32d9273385c4e78ca6c3e30fc5a32c958f2716e8d1b0d63c5bc98d4a66729e318e39732e31a72a5ca6794c3b2a7c0f958ab2b930e719a59e1f, ck 20 0x1b0e56c9a6499763651c69a78c5b62d2c6f26358e9478d32b392d16c66b17c8e38af2a98cd8e3195d858f19f24c3b876392794a6e498d71a791d2c7914bb0fc93398b58c5cca965caa663c6c994e31b7870d654d70f25c9661dc8d46b62f86a57319664b8de34395b239666712c7aca653877c55a4d91cb631c63cca8cd98ccf1598e5c6a8ce2cab8e3c965b0ce1e45cdc4c731e538f8a5c718cf436a34d2f0f8b268d97296cc1e71a706e534e6c5a64d178d4ee334ca3631f438fc98730dcc567263159e5564b346c99bc39657824f6d88c762cbc32d72a8f2aa6651f9453c8e72a32cf215798ace4de32c538c7653c54b651cb93f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_8 : T0 0x714823d168943aac190bd3e ∧ T0 0x514823d168943aac190bd3e :=
  ⟨ck 18 0x68f319878e297c699363371944f95719931ae32b8cd19f11ce389f1625b9319e46e4c6b299ca9b24d3972a478f872c71a5c558ace3e19b1c3c58cf29c65a3587787271363b1393c96e19ca4c9f25b07395933c587953f0d29b3386e4d167319e32ccc670cce3392a7c34ab9395e4cc6a4b3c999a3c96637296a4b951b65e549962b63c6a264f8caf1943ae5c9567918ec38e4763c9a5bc63991b2d8cb2ce4d32aca993672a3c66954cb0f864f3e4cc6653c78c752c999ca98b2e72691de4c1e49f1a95ca63728e3f, ck 20 0x3497168f21ce58b5c59ca86c36f1994cc4e64e372b19a397928e3719c78c67c36561ae4e5332d14b7863d487a3b1361b378b48f3133b930799c98ee4cac3b1b23e1caa1ab8d3c958e45cb278cf2a58cf28c8dcc67e29cac2d6393c39c4d6558cd919acb2e2d1b33952b370e36c361f0d95267873a3529bc56a3538739c6473338cce5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_9 : T0 0x34c2c190bd3e ∧ T0 0xdf2b64c2c190bd3e :=
  ⟨ck 19 0xb14b9d1a26d25e5333c38c5b178535cc59a370b9931b631b3e1b265c54ce6174e45737c3968d2a8de351a594e718779472ca66366462dd878afc5938565e30b71c8c6f161d93c9936326b8c4f0e7e53331683cf1613e1f8ca691d4f0e9a7c62b1c9e0f90a7c6b2632e67949d18ce3791c8f23a585d6539449f2bc6395c698d4a786f8c971a714e94d9326cb1ae533c8caf24a6cb62792728bf91a956d28ccdc6a46b8b37190ee61b496c7c389ce47869e4747c1b66549cb91d18ee33c8e6393e1d4970e5319bc98a971ec62be4cb330ea157c879525bc95196e436cab83b16e1c8d9c69bc56647f, ck 17 0x199c2ce47372639956529b3437865cb1a6c9678c69c7196657ca625ca3a4ca66f1276564bc95c565a2caa3cf941f256cc598f90f4b1c6b25a7c8c39e5655172671b8ccc1e94f18af19c68ce32f94d168e33c599596671339f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_10 : T0 0x1bb1f2b64c2c190bd3e ∧ T0 0x3883b1f2b64c2c190bd3e :=
  ⟨ck 15 0x8d634bcac599545e492ba71bc62e9386d29c98f263e331959c6936714ad93e49bc9a326e4c5d8d72a660ed9474178c63ce78d1c3a3c87b1c998e35f, ck 15 0x418d9ec94e562b278b72652794c5ac396571b26e1c65c991e273f28b9531587cae5325631e55c1792e5f28cd98ce4b29c659e4cb2728cf198b83ad8ce7871c9ac9ca69397265665f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_11 : T0 0x704883b1f2b64c2c190bd3e ∧ T0 0x504883b1f2b64c2c190bd3e :=
  ⟨ck 16 0xd465c9961ac970ee0f0e5e46c9970b9c6c5951a5ce4fca91cae167299c5a365f266335256395d1668b16e591cf8cb29999729aca938d95ac6562f164e7ca36532e532e54678c78cc718769723a5e543e495acac95e554d1a656694678f26632c6597c660f92b8caf921ce2f29c9365656c32bc958d8d23b938d3f, ck 17 0x531cd165473ca9caa725393b0ea652e338c7ca2c74975938d4f198d994cc4eae364ccf1962e4c6e4cb1792c6994c7e32caa93cca6c566996ce0e33c8e4cf2478fc2e22f1e386721de1b388edc3954b28f8a53ca3ca6e4d23c9a78ccca94b9c3b28dc991a373c31e61de52acd18d93c99547c958ccb2f14c36ce2e4671b3c99a663299ce4a9cce54f92a38ae4f28762cf14f23f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_12 : T0 0x1bb53cb64c2c190bd3e ∧ T0 0x13b53cb64c2c190bd3e :=
  ⟨ck 17 0x12cc722cca339e5510dcbd13f1a64786cb9236d2a1f8b49b1687c67c317595c6986c8f2a722b2b9539362d71a78c339670e38b8e3cae51ad45ac9639b8ad18f4635f, ck 18 0x517313b0e21e9e3592ac6f0b8e1af1873874e271b50e9e16713899f0e3578cb1f18e1931f2e331d18f1a70e86eb91998cce32f19a8ce4dc67ca991ce34e19958ad95467950d9fc66639347263e3299cd9354e34719ca98ce5565c1d9e51792cac668ceca9a351c636c4f8a78725f0af8586e1c65f0cbca353c6998d2e4c716e1d0db1656e159b2b0f19f86ca66c939590dac9d874ac4ea3ca8cfc459789cb2bbc58e5456e2d17468f18cc3b8a9d87e264f1ac4e346bc8e3519778d1a72e0af1a9390ef0dca94b94d2ab949bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_13 : T0 0x93cb64c2c190bd3e ∧ T0 0x1ae51a803e :=
  ⟨ck 17 0x4b3472370ce664f18dc56867c43b2c79ca636a43ce31d43af0e3942de534e170ec66c96a5bc989ce941f8d70b1d8ac8e2d396e2b196325b663e1b079c62e2d9573c8cd8cc3e8ac62dc5e951544fe88eca3330f8d29d948cef83873b18cd3ce26d1f, ck 17 0x1165725668ce99347538ad637295956459a3e34b3893b62a34738dc0f4e53c34e474f933c52ce4b992cad8d8d0e71a7267139939e271c9598be52791b71992cc9672568f21b1b38a9f954726f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_14 : T0 0x12e51a803e ∧ T0 0x37aa511a803e :=
  ⟨ck 19 0x74c599cca6a3364e330f2f28ce4f1a1f0ec68e64e4d48cf916e2e32c3673298b1bc6c789c63cbca98d2e55a3459d9239c8dd89ccca639659c5a63693c358cce62c8f271e1ca71f932b1ad1ca2e34ab8d8d4f292a738cb67829ec6b179258f4c4d1b9357152b8a37c646ce3f1a4ac716e465c9b8e54c6c672ac58cb8c78971a3c62de3e4ca98cc699f0b65638f313a3e0ec8f85c4cf1878f2a0f1e21b9fca98d8d2671a333389b789c4f291b933e1c9b2663652b637c2e187e1b170e358d65e2caaa31bc794d28f7, ck 15 0x3313cc998d89bc61ab2d8d46f0af0e335c6319c6378c95958cadc72599f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_15 : T0 0x6cc7aa511a803e ∧ T0 0xe10cc7aa511a803e :=
  ⟨ck 15 0x721d938c95c715b1b0c769e0b9cac725f1a37264c3794acc8ce595c8dd877, ck 15 0x11b258ecc3a6d1545793951ab7238697993c589c79364a67391f25585b4c6cb93493b3074f0778b295ccb270d9632ec8cace59d870bc53c8da33f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_16 : T0 0x19a210cc7aa511a803e ∧ T0 0x32a1a210cc7aa511a803e :=
  ⟨ck 13 0x169d1990e4bcf1872bc523794a71f29936478b651bc38e51d31657859c6ca678a672f, ck 17 0x11c2ceb33194d16d8ce519f0e47386e51d91b1ac5c1b8d71979499ca63ca54c79c6739233cc2e4e372932b64e31b2f18d871f296c4dbc8c6b2ca3ae274a5e51ab1a6e59458e332e472a7934c9f233364dc338f11e54b78c729ca2cbc58ae2f2667195299bc49e632e2b16c77c4732c365b3178ca678d50b2ec98ccb38ce78d2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_17 : T0 0x22a1a210cc7aa511a803e ∧ T0 0x34c2511a803e :=
  ⟨ck 19 0xd2c5a4e98d94e553c664e2e358cac719a671ae354a9a731abc952e52b8d453b93c8e34678b2ec65a4786ce34731a71a8dcb8726561de548d3c653a729e4cc9996ca3c92cab927c94e2b1b3e1658d3c7871d3139964e4719b29932738e74667ca64e531e958d333267c934a1d27cae593367158ca678e4b927916c5b8df28d9392b931972b268cde2a8dac6572b259c68de19c6cc34b92678ce5c99671a38cb86cf8c598d3c5a89d3c9b38ccb1b2b2658d2e4b3199f0e646cd9338ccf1a9398e32b2a6c65d1b8cb32e4d0d971c5a6f8b271b266564cc6bca994d64ce346f23a3658cc9c679332e2c372a73c54a66e6989d3f, ck 20 0x39c38a3cbb2a8e4e5273c6331e54764cbc9998d64b8b934cb8d534ae526c9b431c7cac361bf0e35a2c721f81e3e2b62c729a2cbc6b0f8725c5672596711bc5399d1587943cc678c9b32be4c6c6ca4e339539657ca932e49d0eb932b1b392746aca31b87c69a3631cb790d1f2b2961e33653196d94cc6738b317e4a32a992b7b1ac6566c94e364ae59193b4b16e4c9572c96b25af81cf43634bf23439e1a5b162d8b3e3291f6194f0d9c4ce31c9bc69589df28e31e49538dc318ef95438c6dc8ce2e32de4d258bb15f16632b9624f219e790e50fc94c95ee2ca5279592d8d33263e1cf194e4b919d8c63d9474e790c7cb06f18ce33f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_18 : T0 0xd36bc4c2511a803e ∧ T0 0x936bc4c2511a803e :=
  ⟨ck 16 0x726571a4e46f463a557159361d8cc6e45e298cdc65f2549e36332cc8f1a5c666788db29665655c8bc8e3478cf8ca5728cec7ca38d3272e4ac6c9c6a36534f8d19b433958fc68d872e52c69971a5c65cb928dcc4ea31b3c78ce54b2c6719b28ae7ca8e1c9c3e16cc6c8f2a3658dc9e32e29649cf19c358df, ck 19 0x2c6c7198678d4c8fc364c7c66364e546c95c599b1f294a9cacae0d95d198d93722dc39a978d4acb8c69c8cd4b398dc58c6e46b392b31f131bc633956364b8ccc3733253e4b389cb7ca998b3147a4c5f1a568dc3792c586f14e273c793329b2693cc2db246f19a598327f8b30d83719fca3694e392ce95498b652f18e49b7231cc791ab8ac7631acb1f8d4ab1e29b15c394d26f265c8b61ec94cae4e4c39cca671992ce386b37c5a6946b3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_19 : T0 0xd90bc4c2511a803e ∧ T0 0x332ac190bc4c2511a803e :=
  ⟨ck 19 0x2c4cd8d8ca9cf2a9330ce378c9c5f28cce5172c997863c59b29395e4c8da395394dc9956972965a2df2a92c6e2ad1e34ce3c64b86e5321b9d946672970f865c5c3b1961e672a6e1a86f18e2dc8e68cb663f18e94793c945c5a6ace515ca398f91c961e32786f0d932e538b2b0d1f655947473ca663c68d8b792588de14bf1a561b387c9694d964f18db8d28f2cac9c654e4ce5f0d17257915c7158cf0da4d371964b8f8b4a99499e4748b3bc538caf269591ce51b19be532c1da472e19dca4b93cf, ck 19 0x5533272a33264f30739b269599361d7231e78ace4d2b88af268ec6a6538d72f1993964ca998d32e532ab95e1b32971b1b1a4d1f89365ca5c86ee50dac997238ef14ccb2b2b2a719c78cb0ee1d256653e187c91b399c1ea57c964c5b92b28b653ca562b71368e794a6d0ce2b64cb4f2953169ee31595b23b079c65f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_20 : T0 0x67432ac190bc4c2511a803e ∧ T0 0x47432ac190bc4c2511a803e :=
  ⟨ck 17 0x18f2596cb0c79c668cd8e253e46ce19d932a1f2a8f23a562df22a9e34e54acb2e469c64a8fc599951bb1968d791a71c68e2b637c964e338ce31cb929572a364ce72e2cb164b678cd2c598df18b86b60f338d193c59971a5f22d94d4b25e1d2a70bbc6a615b2a94b723e321e71b18ce9649764acf26261f647ca5e4cc654f28cf7, ck 19 0x33139724e2d931a3ec3650e3c362bf0732c7c49ca653c964ee4cb267859c4e53c6726792cf1a525c4a9c6e32c597c994e3391c792f29638ce5394b92ca363cfc636585d8c98cbca52a6672e5c38e1794a8f2f945c699c64e346e2cd079e32a3f2a563392c6e46997e4d2a9cb25b2ac66992c728f38d4cc636e33709e46d93339546d65338b2dc6338c7852dc7e318e87723919e3c6a54b32c6fca4c721cb8b3c4b93e2e55324dc6a2ee51cc726c52ba4f21f263b8b23b29c62cb8f954b152d919f259c9a2cabc9558d47b1a38ace31cb2e46f866c9cc987b1a631f2352ace51ce5ca4c6729e3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_21 : T0 0x6f95b2c190bc4c2511a803e ∧ T0 0xe20f95b2c190bc4c2511a803e :=
  ⟨ck 15 0xd0cc792c68770e392e39e479528fc58a1f1725e45c3aadca47892cee4c39c963e31b9549a5b1f, ck 16 0x5447865e4c3579322b727279466572635ca36395e2c672c65f166632c6634e718e678ce52c633c568f3c1cce4ce5438d9e4c59655c6655e1b4b2764b2ca69671ac9663f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_22 : T0 0x1c1220f95b2c190bc4c2511a803e ∧ T0 0x39441220f95b2c190bc4c2511a803e :=
  ⟨ck 16 0x12c63c331e2d91c99dc16793172966c5338c7e23c8dce5192f298e50fca99bca36558dc95316c79525c9a8ee51b25d9572546718f94a16f1e33c274e661aa9c6e534999c8ec95338d93657932c98dcc95e4cd1b1b278662d9ca999caaf, ck 17 0x3318d86b1b92cbc2e39327c3964e1d2bc2762d94acf29389e354b1727c4d44e63731caa95e331b94b4c6cae49c697265371a5c9f28d46e272b5954c9d16b83c9b2c9c599f1a2e338cb4c9a87c678cb272578b0ec66e28b3e4cb1b165c672c8e58e53c6654e4d9c998cb6393c6a363338d3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_23 : T0 0x29441220f95b2c190bc4c2511a803e ∧ T0 0x6925b2c190bc4c2511a803e :=
  ⟨ck 20 0xccc63c99c6a972598d8d54e46e1dc65a654a371e18dd1339e171caa57c5a53a5634b2e1a9cd8c72e52cb1c6bc66529e3594ccb25b1727ca9361e591cacce1a3cc3e53316f2998e8b3633349ca3695718d875e34c5c65b278a8cf23c598fca9690b73332c998de4c65e34cb4b1a5c3c64e2b6378a9ca3c963e54a954a72e1b5c6357c9a4d998e34659933c8f869cc92e62be2c2cbb1ab91c9986e34ec52ce4ce37713952e2c7613d92b4b8ccaac8e57869d479531719e51b2cb2b0e62f92c2e58b8b8d2bca2bca3638e52f2a6a78c9b1ac6c5a391caae34d632d1b2c9f298d328be4b38d53c3a94e3c0f6f, ck 19 0x4c6c6ca5c8b938b179531a671393e265c69e194add0e52f8d4b4398d332f2562db2996718e5633a26de52cd253cb2729a352acf2aa4e4b3ac8d9b94a6398b71967139bc8c69d8e32b0f2365c3e256c65c9a5b2a72a2cc5e564c69d64f14ba4cc7958be32c9c39cc5a71aa570d9872d91dc1cd8e594e47c361e92d3338cf81e27cb15ac5e2a5c66ca3936372785ccc4fc4b38ca96e1ca46d3ca6459e1f931b1d06e5463be4957949c6d168f295b263f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_24 : T0 0x1be53c925b2c190bc4c2511a803e ∧ T0 0x3763e53c925b2c190bc4c2511a803e :=
  ⟨ck 13 0x348c9bac34b1c9e654d94a377249d867b, ck 16 0x31946726e472b0da335955f324e872673469cb9464f8cdc3a88f0ee1b433a35e3332c95ac36ec34e51b8cd8cc6363e4b4671a3c5a4c76364f18d78719ce1a92e47cb18ce273f164c78e3319e49c69e30f38d2ccb7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_25 : T0 0x2763e53c925b2c190bc4c2511a803e ∧ T0 0x1be13c925b2c190bc4c2511a803e :=
  ⟨ck 22 0x46cac63c9665cb238e339559c94e5879c68e4dc8d69189e17e0f2ae19c5e534a39b0f2652dbca4e4672b8723e591b30cb91b3c6964bb263363e46c4db456631e33712c69b8b3c8de2729c38b3c2d98f078e343671b9526ca638cfe34b32b946a2d6b18e64b2e1b2397f18e6361b1b8cc71e54665ae5498e38ab362b7198b9728b7296c33939c95ac898f8cc79978721dc83657b0e4d267c938d9326c9ce529c7265f252e9e1d29c65a19cf19a2cf18a379978cac3986f13a55c8f234b92cce552719794c725b3f, ck 13 0x2c631b95372acb1a946e0ee2c6f0e349d278c99ce527c4878e3cae83b19f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_26 : T0 0x3763e13c925b2c190bc4c2511a803e ∧ T0 0x704763e13c925b2c190bc4c2511a803e :=
  ⟨ck 15 0x23b2c6c69c6878d8ccb9474ac9a378b32b95325c6765349ca3c663f18b8e1ccf25326e2d58d38cf2950f1b1e4ad29c33c8a7637924b8f16978f, ck 14 0xcc1b9cb253a3391b2b2b91c63c5e35c8d98b652b29739295ca6d8a572b2f1987a54e4c6cac6f1631b29e539465c69cb94b3326c6a34f8c667298dcf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_27 : T0 0x504763e13c925b2c190bc4c2511a803e ∧ T0 0x35caf508803e :=
  ⟨ck 18 0x154b299539c38b64d72a9718e639c99a2b2e346b394a99a726369725f266951e643cd26e4b33269c9c96bc96945d3067ce456638bc3a3c8f1a565531cee1ce46b2cb1d1567ca3596362a72e332ccb95271a33965c65978cd3196538cf198de34ca96c66cb94c5d2694e631cbc958d3b2a1e15b4793c586ce664cbe465d2aab12b3991cac6bc6661971b95c86e85e3e46cb274a3999332f3ca3964ce4e350ee2c78c9caa372b941ec959363c8b98db15a59970dca2b923670e3978cbe34c8f1b2a668b3c996c5664f29c96961f92acb2ab191f258e4765626cc38c7e29cc6ef, ck 17 0x71696271cbc392e1c2e4797c91b871d278790cf2533c3e330e6c4f251e30df95299b158f8b438f166361771f26562ce27271b86cb28eca4e716e34646ec3c9359e4aaca66f28ba5394c5a78b278729d32a8e363473c668d64af943c95964729bca63599331b2e637946c4995763b263599c647a3e4c64b3972634b9c953391ca7c1da3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_28 : T0 0x6905caf508803e ∧ T0 0xcd0905caf508803e :=
  ⟨ck 20 0xb0f255ca95a53c36551cf1b1895ba88ecce325b165bc54ae33932ce531b173ca9964ab2e31b2b94b51a793271a6c679259cb299ca4d8e78d4971c994cf1962cde332b19b1a6387c99365e32a562c9678f0e67195e4c36c3394ec31e7296653e4b1595564ca9672a7c4d9a0eccec61d9f291d2761b90e4f28e8f94a99c59b18ad94fca4ce4e1cd8d1719e1c5b19599b88e32f28e7278c656363ca5962ce5ca98c6cae6c69c6616c6ce1de3196ca6726b90d98f293aca9c4e591ce5364af1a8dc8d38e4df, ck 18 0x4714d8d95c62e5474f29a37139b0ccc9cc6e3586b3394b328eca783954dca5565f28c671da2c599c6e1b152cf1a2dbc5965513a71b8a4d8e8f88f1a65c598e33f1638e1c97330d86e4b89cf94a98e17466bc4ce7164761b6e2cc6931b1f1a62c9f2a53387c66472d87e49d3328d9c92e359566650ece55c6a4e55931b3970e639332f0e1f8ad4657499965f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_29 : T0 0x36b900d0905caf508803e ∧ T0 0x26b900d0905caf508803e :=
  ⟨ck 14 0x128dcc9198f38d1c5b19790e4dc664d721dbc56594d951591f3948b6715c54bf1a523c65ce4caca595e1caca71a6705b9e55253c6b267c38b1a39d90e4f0ee2c32b8d6719563f, ck 18 0x1471b47266932b7143c94e53e95267928f0e63e2b1c6b2e1c699633caf1394b951972a54bca8f2e1a34e7874a661b38f0f1ae4c653b291ce635ca64573c66631cae4fca66339272ce1d1b899c70d9b929d1ca5ca9c69378717271b8c670f2c5695ca619c69e34b2c3e1c6f195915a72e5392c9de54179c6c998db246c6b278d197c53983e31b2e32c64d8f2c7c954e355e345ac2c76634d2f152ba2f28ce4f1658de4d2c9c38cd4a7932bc1cce46c693c96b262f932c772561c3f29519ce38df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_30 : T0 0x32a100d0905caf508803e ∧ T0 0x22a100d0905caf508803e :=
  ⟨ck 18 0x68dccc64b63c652b1531ae53ca63e4e43ac3967898e61d937198b86f29c38e5f26965535951b2e32cc6593cc6e4b29e263b27324e65938d8d1b726b2a6e236ca4d8d873371a33633c66634cae49e553725e526991d2ac67ca63954f28d94cfc58672639395e494e5e5523652f91a93c56338cce4ecc99367ca1e4e528d8de52c65c554b392c759371a1d8ce370e8d4a9d8cde2d09f236661cc9b8f26561b1ba5e32d166f, ck 19 0x146a3ca398c6d939706cb8c9b8cf28570d952d29f94cc6972958cfc9386d8a6ac723bca54c6a5e394cc33cbc9387616749a578c8f295e31c998dd1937199339c65c59652e4cf8746b1498f3653934ae34cb2f078f28e37c593562c699e4c746c96571933e1ad299cb19a1d2794ae5c6a1739332f898ecac96964e52f269694c1d978d89d3ca42eb2718de338b6332c71a67c63694c997e1971b219e33931e1b199cb2bc3a98c99e4c52b957859ccc634e4f91cc6646ce3c3af22b2b92cd8a74a8de32c97365f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_31 : T0 0x6a9642f508803e ∧ T0 0xd28a9642f508803e :=
  ⟨ck 18 0x4cc53c3c35270b1cf19a51bc698e3633e3437165c67c8b83b15b85b4e34f0d6139539c99786ca8af6532662cf29639793295931e1b2ca5d8d13bc599f0678792c6379165279319cb1bca56c4afca35632738b529716e193393ca959365c9978b26365c6728ce51fc391e318e46f28d94e359e165d1c963a33951f2a634ce2b3934cf0e37269a55e3315c2f15326e372a3b268c729c9bf, ck 18 0x151c7198e392ac695e0bf0e1e4ec4e91572c6f24e1cd94c64ec98d91f94cc8f268d7191c4f8cace547e1c7137931a4ccf2a67c663a46c96ca72699338ce4cbca664d4ce5f28787330e364a9f0d6978c7236672364e2a6cbe463c72bc6a556549a2bc6691f1e4c6c9b18e5392cf261e6638ce4b9387c68b65855b2b91b3c993e32c9a62c639e50f47c38c5e4f294d8bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_32 : T0 0x19b128a9642f508803e ∧ T0 0x3721b128a9642f508803e :=
  ⟨ck 14 0x1499a37296370ce32cf2946e46a729e2c4b7c8e4656e7251b1e94f03e332ca533c16e365f, ck 11 0x11613f28e534e29f146e3c4e1acb0ce5e1c68bc3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_33 : T0 0x2721b128a9642f508803e ∧ T0 0x68c642f508803e :=
  ⟨ck 19 0x1626f161af26338b60dd7194e7298d9b198e14f2b26e525e34b2cc78c5655c666794d6158cf52567ca0f64ab3278b9324cb9ca93b8ca595b18df2366361cd8387ca8c3cb16f23c2c31cf8d38d94b2a7c85d8cc739c38ab18f978d32ca4eca639394d70e4e4ce19e4cb92dc4b26ce59a1f0e1ce4df1a551d18e6725b2a297c56992f21e696307653f18e333c978b22e3e4b1ca2c9e497171b953c6a3991e2c9b38a96f8aa51b30df2ca5ca2e8cb646b8af0c70d64f1e1b38aa7706d38d38b589b259cca3278e7197946a9c3c98f91c5a1b3f251e31178f8d1971a6339572aa72a3e347728cd6549ca8d79325bf, ck 21 0x4c68d970d838d71b8a1f1a4ace578d4c62771a3712cd97c6598e32c679549b87319c729c64e34cf92cb32b0eca1e36637198db90af270cf13a5c58d3b8d1b1962d39ca960f3945c970f92ca72fc5866e3952e33a8b4a6731ca3e2ab309da6e1b1b4b947253724cbb26951f19639718db94c5749a3c5a32b71a534b8b31cbca5994d9a4be4b1c85e87cab0d83b1f94c95d165ca9a71a8f0da53f1a6363954ac85be0ec6731ae26ca67874e4cc659591cc8fca8f1958b23b948f25aee1b1a4d8db8c3532cf1987b2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_34 : T0 0x19d56c8c642f508803e ∧ T0 0x11d56c8c642f508803e :=
  ⟨ck 18 0x4caa731a2cb70da68acb47873c9a595936552bc9718e551723e2ce4caccb0f94cb26e52c699ca97257927169725f1468ec2b653b1e32b2ac5b25a786c99c6664738772a78c66935a5717c6958d1c798ab3163b1e319a7931cc99b86d26f0e924d4e721de51ac6b2964dd9519cf, ck 20 0x32b2cca69ca968677258d951e4cbc3a3c64e34ac4e5c632f11e4a778ab2a52e2af60f38659b2a93661cce4b7266ca5983bc8b8d595f18b2d8d8b29e2ccc9c6d9532c33b39459c9a5c3a63331b9caa5934a75e30bccc62db8d25b06e6c6b92b29b16725b8ac4cea36c38dca7162e7268d64b298f2d871a3d8ccc66c9ca571f2a99591d61f238b986c7e353189e472e2cf2a634cac63ca6e333c2b39478bf18d8ce4d88f3872a5d8d1ac5ac3658acf1e34accb91c671a0df2e2a1b85f29991e1cb5c63b2982e9cbe2a1e938c6cce6c8d96867c92c5b2ae49f94a3ca3c8e3b0d39c31e1b4c3b3167ca9363655ca995919b296d965f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_35 : T0 0x1a796c8c642f508803e ∧ T0 0x3492796c8c642f508803e :=
  ⟨ck 22 0x3498cce396346b31e7163ca8b2a72b919ca997ca6662ccb62727387314dc586e33e5119d9b1bc38e389c19e2cc9b2c7e435c567caa652d93951ca9c49e53794b2a7199b0d966791b1678acab2b8c63c8e36538dc6636337195964ce8cb992b61a792ccbe4c9c997329d194b5638d7159c78a5627c6e1732c6998dc9cc68b369c4ce51cd8f1a8db872ca659372a72aca33c3658e63e1ad29a36371aa1dc38cb4e39531c65678d17958f1a62e38f299396722e16fc3867a531c3b0da7194f2a572ce31b22b8e54a9f3649c9c5933c3695cc3f, ck 15 0xac72c3b192e52f23878d2cb8c5caf19693631b98e2d2729f196859c55e318b62f38b2c8e3e4cc2d9dc399646cd8d919c78cc711e4e729e529c4ec1ec686e4b78ab1b19c63a967298c9e58cdc6647cbc95a62ccace4cae4a74664b72783caa6573862abc9aa471b8b5c32e555e196954b0d9f266568ccd16e0f1caf2a478de54ac6719f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_36 : T0 0x2492796c8c642f508803e ∧ T0 0x6bd5ca3108803e :=
  ⟨ck 17 0x474c8eb1a8e5962d31d931b44ebc9874e4f1a2d64d2f2358731b9327324ee562a7296b2ca6994f0ad1e5e34b26b0ec8ba5655971a8bc5668d37c93392c5cae2d13a978c6672e51b1cc939b2a558f2e4744e1cd89dc9ac4e587c5a951afc879938b9333234e393cb2a93871f266196ca58fe233b3146d8c71f0b64f19723a68ace5793157233638accbc62d9c94e51bf2638c7855b1b0dc66e50b6c8e69c5a8f23394e5782e5c68dc6a59c8e618dcce31dca5793318eca1ce4ccc7ca2e38f1ab8d29cc718d2bb2665c566938f0e3f, ck 16 0x93a93c669c8b624d39ca785a73c2e38c761a3ccac595638f2272e4fc463e2ccca787c64e1cce19585792fc1cc399e079db⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_37 : T0 0xd60bd5ca3108803e ∧ T0 0x1bb160bd5ca3108803e :=
  ⟨ck 17 0x4970d9c938d713ac9951b19e37186dc1e1d8b4794c68df198e3952c61c6b8c7391cf29561a9e1b3b964712e49f872c1e3c7c399661b1784b9527c5a33f, ck 18 0x265992f2ac6a34e82df0ae4d899c4ecc62d646ce5c939792ac563e325719a96553793321c95678e54bc70e7ca9865e25e0e5c998e93e158f0d8f1bca91b1c738cc71b8b326c78c4b9689d9c7185c5e962f873326f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_38 : T0 0x13b160bd5ca3108803e ∧ T0 0xd62cc5ca3108803e :=
  ⟨ck 18 0x19c1e383b4a64bf2949719e34b2e4cb515a657c539562b2e2ae1aca566e3499971b0d58e33e5523c6b85c6b1a99c3c38b2e8b95583ccf162ce39e51995ca5995931acf166f266543b2b96189bc6e29a353c6359c68e3595d91cc8d74a8e51bb259365332e4b933ae50d6c71a4d4cca64fc8ce13ce4de54d1b256346dc8e516ccaf2a638be12bb20ee3173ca8e46d91ad236c67c27648b6e2c3fc9a33389b8765532ace2ca4e76519b49c995964f86c8ce0df0d8b5e1ca634ee351b18ce39579253954cbb23271e71986b62c63937f, ck 15 0xcac8e373198f28c9978d2ac9e3c91c9b7239919d62cf06d9633392b1b0f95c65a56946cc879e53326ca719b8b2f199651ab1e61b19e2b652a77⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_39 : T0 0x962cc5ca3108803e ∧ T0 0xd20cc5ca3108803e :=
  ⟨ck 20 0x1258f1aa65728dcac3936913c659e64c70b9c32f158c6f18a7299e5478cc63f0e895e2d364cf90e71cf2394e471971a9e2b8727263e22d549f2ac9952b8d2bf068d71c6e26968dc353b0de31ae45394ca4f2e527ca526f8564e970a5e3471998f26e51e351bc3b83a26b9cb296a34b269c599654b3ce1e2caf874a2f139c3a54ce71a54796358cc738ccb87549e34a59742de3c6871593e26d1f18789cb9722e50db29c6b86d278d932e2acc994e59716bf18e4ab2959e3287e34a8e0ef1b238e332647e17932f2a36e265c6595c635986e52671cf8cb46f, ck 17 0x52395c1c97983934e70ce2f91a728b92e72178ce2b27c8e37c1e33941b38cbc3a5655f263929e8b56546b2746a7c60f83592cf258ebc46539332f11b715b8c70e78671b2b09d8d26b2ca794ccbc1f92d14bb1b2a4e6325e49c9fca36530e7930f3933136ca1ce9ca2ae52ccc4d9b266392f1be53274564f0eca93664d2b8a7389598d92eca3be1c8e572393cac636658cf952c39297f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_40 : T0 0x19a120cc5ca3108803e ∧ T0 0x37a1a120cc5ca3108803e :=
  ⟨ck 19 0xbb26724f196a5658d8b25b299f1389b9336362a726b1b265ae49365c1b93c5f0ce19c793386c74e51a794729ca5cbc98e2c58dcaa8b86e3e52ab199f1a63925e471a4b3c558a6e4665ce30f2ccab38b0ba3c9be1ac392c727c39a2fc6aa3960b95e394ab31635b833c8ce5ca7267931c6339cac538d9931e52e32b72986cb38cb4a7e4a94c71f1638e4b1f0e6478ce3692c695f91c8d6935ca59f19652678cac36e3119dc395e528d8e59706b8ce4c72be171c62c786f29a4c378c7c938b654c7e51c36c533a4b959c68e457f2a91c6e5156c72e1c6c7929cc9979463b28e478b3c998cb2e567874635c64dc65f, ck 18 0x5c3913f2993586d0c7e45c985e37158f8674cac8fc5a0ada31f2a4ac7c592a9f9498b647c68e4fc63871b68ad0b4f0e6338678ccf8719718f2364b4b931ccbf1950bcab8d4ca67958cc738721b3c99368ce7950dca61b738cac67194f239c5b16547133a379323e5c3693657c6949993cc6e32cb29a3c2b7935165cac8ce4f8a6b2b07a58bca5363b15e270ea2d8ca727c5a2cd19ace19dc919e33279e29b131e33ca8ec68f88f232e5c96651b272e58b35f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_41 : T0 0x7087a1a120cc5ca3108803e ∧ T0 0x1b9639087a1a120cc5ca3108803e :=
  ⟨ck 20 0xcc9329e2bc61b5879c392b3953863c66f28c5b8758c3cf097391c67932b0f1b291b8df0cc4e71a78cb93650dc52b39caaa857e30ec671c3b132ec952e94725e71a661de3546c6c99c61b666652677c6562b8b8c8f0d95633c66e1c95ca56d85568cb1bcb28d2e9c1c6e39552e1f869a7272e4a8ae9964f0b1798a3f94d2b269d0cccaf2954e8fc9299e3232b8b2f6178a47e1c78c559670d4e3989f1962e4dbc692794d2370bc4e51be4c64f1664c6b8cb1abc31ac639f9323659c6390be3c98f93196c5c4f152e4e31c59c2bf24ce4f928f23a525c667c650f9652e3caa1da33f, ck 15 0x458e4cf26c56194ec3a9e173c68b91cb38d64b29ce471b0e657239625e97c519cae499e471c987c9378b2a73c36565199e532738bc664cccaaf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_42 : T0 0x139639087a1a120cc5ca3108803e ∧ T0 0x3a286239087a1a120cc5ca3108803e :=
  ⟨ck 18 0x66933294f1ae583338f18b8ee318378739ca2b9f1663958763470ba370f856631ec339393728bca638e2b19e34cf8d49c1cae48fc6963552cae4d33e35127c0fc4746678b0db46b8f0e395631c3b0fc2b1c6b8df03e4e3931e1967466e30e51b3ca4e5586748fc1da58cce475c7c3919e4d8b39551c994f2c72a5953e34cc94e0e9c9ce53c2f88c6dc39372395e55542ce718c761ccc9cc363788f0dcbcb25c98e39617338cf9466c39932bc86d8cd8d99271acf21b652b2786dc653329e525c56f1a658cce3f, ck 20 0xd331b16c69b18e932e4d2799c1b6632af1925d72927178f28a738c78d2e1b51b8c65e31b2e532599c6c659a33ca32cae565c34e59f21e34b954e1a69c5cb926cc5a9c6791c96d1e3332726e46c9c9a7264ce4dc99a33c39653e4cc6a64dc6ca338e3467933719a9956535bc63941bb9382f18f2b233987e3471a3c6b45c68dc63e1b24cf1c959ca78cd28f18578f0eb195c7c3623e4d1ce32b18e2b7932cac6c9a370e6792ccb22f0d8a738e35b2665e497265616b2c8f9371666476952738cf239a39c6a56c5e2c6a9c6a54f1b1a2e792b33271c56728cd39953c3961df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_43 : T0 0x2a286239087a1a120cc5ca3108803e ∧ T0 0x39806239087a1a120cc5ca3108803e :=
  ⟨ck 21 0x143963ca3952dca51ab2bca4b8c9d8d31765332f18e363539347952a74a8b2fc6568a65c59e4ccb91b30f950f24caec65ca938c78de1638f1999c35915e47719899cc7e34ca71a72c64e2ec4e64e1b4e33c9939654d586cae2c738cb1aae52caa71a8b646cfc5665338cc78c395c6b24f9317299792b459c999f1968b31ac6996794b39346c792c733e14cf1c4b1e5393469c99c6f0795724d29f1361d31b91c6e3e4a64d8ad2f1a8aec99c353a56678ca9ca8ce29b71858d9c6c67870b63378c958b7f, ck 18 0x329c9966594f18d9365c593970e1dc8ce1ce4e28dc99e51a38cf1686ccf2ca699f138e551ca792d295873ca8dc98d39331f265ca571e1c6338dc36564de138dcc661fc58b62c99e32e62b4c9951e3978b0e72b463a4e333c8e596e1c26f30e71b89cb465718bf16961cb1a78729cb26ca672c664cae4f2694c5667646d94d46af837219f30ec6664f2667925c5b2b23a358f91719c8dcc59985f194e46e54b2bc339394e3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_44 : T0 0xdaf449806239087a1a120cc5ca3108803e ∧ T0 0x1ba9af449806239087a1a120cc5ca3108803e :=
  ⟨ck 15 0x4730cb39731319f195878d2e3295ca9ca663f232e9259c979c873a1d17934e1dc63339364e2cd0b7b1996331e352e557, ck 14 0x11b1c8c6e33c32a7299363797199531ce478f1a38bc627664d364b3c3a318c7e543e55465accf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_45 : T0 0x13a9af449806239087a1a120cc5ca3108803e ∧ T0 0x5449806239087a1a120cc5ca3108803e :=
  ⟨ck 20 0x51b2672a653939c398e4b8cd86ac671bc93a9c96394ce55c54e652e34d3c63c6958c9c8e78e331b9346c764cc694e6372a7168cd8dc6cae534a4cccd8d19933c6e3949f1b169635c8bc4e2fc2ce339949c6725b28d6c66c58e634d3c64b29f2693633933e4718e5ca994ce7071e2ec598d33c699998f0767c596634b4a3e2caca9ca6593c3a654e54e1cc794d2f0cce54b8d8de353198d3728d8736570e66545b8d19e33c5a5a53e525c56693ca6654dc68e57165786ccb1b269e1c6634af19b14ce38f24e722d2cb936347caa329c792b933c658cd926e33c8e4c798e3f, ck 17 0x45ac2d87b2a0f927ca0e791c3cb8d29cf1a9a4713aa61f0bbca2e0e794e34d2b2b922d726e3333c8d8b9341b58f17258d1bf0e9439c9e346719793317166ca8bca8f1e4695cb2637323392b2fc62b2b8d39439ca378e43633372e2c78c98b61673c65564f2a9691b458df26698f932a70c7986cf0da5c8b393e23c6633f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_46 : T0 0xd22955e23108803e ∧ T0 0x19a122955e23108803e :=
  ⟨ck 19 0x4552c71e3c1f18eb0e3caa278d2c5b61cc8f6264f38664f19927f22d8cce4b393331ca571c3af0e9932c394c79463c67ca2d9729790f0b633728d9652c7ca9ca99874e63587e343639cb225e364b38f22d6b1a5f0e952ca719c93a3e513d454e95e4879c71962c5f1673943c8a793cac56ae4a4b65637073b28e5b870b932e533718e4acc65b3c68ea2e64b33386cbbc6197163617384e67c1ccbe344bc6c58cbc9598778b49c958b3c66371a538d638f8a7191f87326386cdc64b33c6998d94e27f, ck 14 0xc1e6c3a4f0e9c691c69e0f19dc1d4e33472c6394cf2a56579524d95d28fc9331b8cab158f2e3319712cbc9a2f0d89fc64ce4b83672ae90ecac36f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_47 : T0 0x731201a122955e23108803e ∧ T0 0x531201a122955e23108803e :=
  ⟨ck 15 0x14c63c6ca4e71a4e25e318ce5792aca8be3259f268a7339866d0ec67ca878ce4ca5c978acac67252b9b8b2719ce0d731af258ce2a738d27c658a6c3d1a70e2ee326c52f298de4c68f293f, ck 21 0x1263d2696c8e2ce19f06c6793ca46d265e5653360f4d26793471a65c63c69a70d4ac9e8f870f2b0ccec99ca554d92e4e4770ae526e37856cb2398e178f29272b32e32dc874e58f8d2cca585d972966395946e3c664e651cb2f1a85a678f199e4d138d7163639933c63b0a9d38e537ca4d3661b2728e39e34731cc6a726663371a3338d4b8d634be171ca59cb259998b38d65c593c938742ee67914e32f0795c651b38f0e349c63338f8c9cc8d8cbe474c6619ff198e58c3739319592b728e549f873158e36713970ce1e3e4b2a4e2c6f0e720f38f933458b9c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_48 : T0 0xe6254201a122955e23108803e ∧ T0 0x1d626254201a122955e23108803e :=
  ⟨ck 18 0x12967159658d8d32e39ca38e8dc53532ab9b1930eccb1b29e18ec3e29ccae4caa5c9caa397c92d278b1693c656c99b865c45cf8c96b1e2d1c6a71a3a337c9638c6b4569c36371534e538bca3e1d18e578c72ca95c68d89f1c678d25b1b27ca60f6472b38b32657146f1e3436957192f18dc68b9f, ck 18 0x54394c3e46ca66cf14e1b653471953e4d27c98d4ba33c969267632d991ca6c6bc62b2b2c3938be3526ace33262d8dca3b24e93695f24e5a46a8e78d2e28b748ed13a51e54f16662f9466c64d3e52746a5ca967265939938d4d2ce5371a592dca65e531c533639c54ec9f23a338c71b499979532698bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_49 : T0 0x15626254201a122955e23108803e ∧ T0 0xc3054201a122955e23108803e :=
  ⟨ck 19 0x46aa4dc4f1a721ce38cb82bf28da557259954e54ad394b7239362764b38d469718e5e2a3719c6e570e52e1c54de1b18f23e2d29a53e346952b3c58ae5619cce71658e9f1663954659cb38c71e34c33b8ac8cf197199653f18d94794b3271967238e5c654e4cb8b3e19662b4e337259664de52d24ec6c968d394e1cf138d996794c7299567298e474abc59478e338dc533319e27386d3f19398c78ce4638e1f1cab89c9c994e1accee168c7c38e27c931f0e38f899cb8a725638cd874bca2f0b635f, ck 17 0xd1a5b0c9cce363c62e4ce39c62c6d94cb27c3638c8fca32e31bc8e4b4c99c59e4ca69c8bc5654b8dc678c66705e64db268f91a7258f26b0fca63638b4693c59c695599e2cb436a4e534bc47b92361cf268d8b2bc599e52c5c58d71a72a1ccf8a962cce332ca99f2b1a4f8c56cca63539f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_50 : T0 0x83054201a122955e23108803e ∧ T0 0x19d520955e23108803e :=
  ⟨ck 19 0x2a71593a531bb0e393272716cb944d96e1f28d8ae334a7193c9e4745ca63b319f191b961717497ca3332c6e44e99ca3a4ce78a83e43f2672b265e4c9c38e5b1a58cf1a59673c668e525a716978a58766723e54663c8761d79319cb266994cfc94e61d19c94b97913c61d1f2a9a3e549ccf14b654ac6caa947cab3925b1b30da353d1794acb139647c65794ca7946561cf2a4ec49ea562f2596e5436392e1b3634d8c9f1aa4b8cf29933a553e2d255b15b1c8c78a6cb718ccda47726a0edc64cd9f28ace4ad299c78e472b9515a4dc5398c7c9656e52ca8e98cdc564df, ck 19 0x146336b25c5a593663478cf238d395caab264e656258adc72e334e3236c666e464f2bca3a4c78e354999c9e2731563718e1be4719c98d1e0db7258f2958e3e3459972339cae516d25c2daf259683d0db94a65c7870e7c4b8ac9a36e36594b318cf1999c6c4e78d239cc99b8d33315ac68734f28cb8e532f8c8db0f172c64cab8738caf932c69ca8f15937264e4d6378b0b68d7159c8bb26a9343634ce5c6739728b1ce5346acf0e6789f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_51 : T0 0x6692a1d520955e23108803e ∧ T0 0xc40692a1d520955e23108803e :=
  ⟨ck 16 0x6cac6671a58ac5b1a9ce4e4c9bc62e6471e499d8ac71bc6a631b2e54623ec5e2b4ad19cac98aef14ba4674c6ce51d2bc84f1e513c98f2694af8caf, ck 18 0x4d18b7136358378cb25cbc5991b38e332e34c66e52719c59e2c69cb4a7c99362ce31e3319c994dc95e30f1b31c6f28c6e2749e4998d729672636579372966332b8aa38dc598f92cc78c9398f198d8ce31b3c2c78795c33958dca66e514e4f28e347c99365b23a6f22b932d2e651b8d31c69e499cc6d198f8aaccc99bcaa661b652a670f934754e19cac9b8cc63c3a58f19f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_52 : T0 0x840692a1d520955e23108803e ∧ T0 0x6342a1d520955e23108803e :=
  ⟨ck 19 0x171953c67159c61cbc9386cae49d8ce49cc9b28e3e1ad316c653e34a8f3ca52ab98c7651bc2cb39330de1bc64e63466717833b362cc58e72c98fc98d4e58d2b6475c49e1e2d46c61b9b23a3e4d19c671b8a55cc4e9c6e0d4f1a3372639e52964e59933c3531b2ae29c6f18e991b651cbc85b594d89ce32c71b1a972e13b4a794f9466658d1c8bf1ca695c8d8adbc298de392791ca99ca6c655971a9935b91cb8c3ca4f1a94ade547171b2b1993c663718b698b3954b71664b97196e4c65c35b19f, ck 19 0x297319516f296661ce5c98e394653ca57865c71a958ef28b9332693c5a3e49bca398ce62b197299591f8cc7298e8b594d8ade46c4ecc9656594ca54d9ca63f0b6538d3c61d2b2e4af1646e2757867273299c38b4ef05e662719ce50ec93e1b22e791c6c6c6297926f236593c639334b8d38ccb1572672e53319ce31c5f931a53c5c8da1cb94d2997c664ce4cce1de2ca6ca3392dc2caec6f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_53 : T0 0x4342a1d520955e23108803e ∧ T0 0x334a6120955e23108803e :=
  ⟨ck 22 0xc6c68f26c536551ad8b654e52b2aacc670ee2c8d6c399c963e2cc8bdcaa68b1b65725a317193e51b92f155a54c6679276538f2692d95631b93631d32ac638d6e33355654a62bce546599c719378d2cc6ca49e337293956c4e4e4e4cb6473e48ec9664d9c3c964fc4ca6578b331872b99339371a671a9a527b87239c64ce5594de294dcacc6966b711b8ce1729e2cc4db24e7234ce559e332b62c2e4b970c794e35c946e5993e52c664e6715a57163933a5e4a70af25ca1772691cd8a7f1873929ccc7293378c5c559c97934b91cac8d929e472bc94e3396372595938d94b1a78d70ba4f03e1d92f92cc33a4f295b1a5338c67c2b8c73991bf, ck 14 0x51c38cf24e895c7c694e4e3331acaf078cb383c38f8ccc66553c6c6f13078dd93328ce3d7161b6319a5b23a45f8acb29c9a9e32ca9362bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_54 : T0 0x71c34a6120955e23108803e ∧ T0 0x51c34a6120955e23108803e :=
  ⟨ck 19 0x51c7138e4f2633c989cae3463f1346bc1b26e4953ca4f2f0ea8e3439c961b3e317138e2f19c0e79c9978392b91cb267c59651c7c94e719a8764de2c9ca674a3635c5af26296cb95392719ca8e31f2ae54c8dc9c9a2d9553195ab3c5638e2bc34e1e169778a6d2b1a4e34f1694e33953e45c70ca738c7c598adf24d8c71acb8d8b1d2934e572a3994af8ce552e5119dc387362d8f1a971a3a32cf15978970a5f22e363c9a1d64f1992f9349ca316e637286e59726664e2c73c3363f, ck 18 0xaca33b258f1a4d1e534ec5917954791cc6caa34f2638d0e2fc9616e4ccf8670ec34b9595c8e2dc68b1e1b1e34a667e1c73270bf238b624d4e5e48cacd9786472e561f1652e4e78a8be2d42f2958cbb0f0bc34bc52b3a51b946f91d316c61e278b3c65538e724b9477268d31b29e3172667ca92794cb8fc3a23cb86924fc3e50d6e3163619dc64f925b1ac996297156738c991e1f1f0d8672e52bc278f8735239c929e4e52cac69e4967161f78c3a7199526c3ca794cb266635b165c598b7c5951cb16f254e364cae324dcae30db2692b7238fc5aa532c368f2792ca3c3ac36954ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_55 : T0 0x69b4426120955e23108803e ∧ T0 0x49b4426120955e23108803e :=
  ⟨ck 17 0xc56478d3c8d8f2636661cac6e46ca7c588aee2b7298e566472d94b1c78ccca9e47349c598e54e29f8ccc71716335c95ce32958caf287e44e3cf195271b15c8ceb91959c2b4f0f1a664f950e53cc4ca73e4f19a64d6526716939f, ck 21 0x4364d2bcb1a6173b07c0f6726643785f29539c6aa45b94cae45b0dc58d83bc33996476558c61e718af870e3c6f166383e473258de54b94ab4b1b19c667923652fe5516c89bca79530e55c68cb1978cdc95387e552a8d564d92f169bc5313e64e25a71794cac9cab0d8678e473c5b3c91ca9c39b076b8a79531ce18ce7194d961be4c9e51586f0e38ce3362b4c65a3f6315715b189e71cc6439571d2978ca8f2a94cf2e5e1ac6a19723bc1eb16a51b943df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_56 : T0 0xd26a84426120955e23108803e ∧ T0 0x1a3926a84426120955e23108803e :=
  ⟨ck 18 0x14a7458ec256d89b4b61f0d963993ca171c38ee0dcaf0e58c5cb89a5635718de51c997319f294ce692b8d86d934ca3c9c2ba792d2b0b4f296ca4f89a365c98ecaa52e546f91d2b24dca4e4c6e4fc98d524bc5e532719ab31e3136c3b91a552bc54db3ca471d2ac98e339e1b298ccb8d3cb25654cbe4b31839c7c4ec9f, ck 20 0x472599ca938ce4ca5d3c985dca4ce92c71d1b931a7896b1f268d8b8c3726c6178c75e195563c6571f0e99645b279299d323b91b0e45b1f718ce4cd8ce5258f163e5318b394c2f9718d6372578c672363c719b28b992739e319b16746d4a6c36c1b963ca6539563c5394e4e46b1fc38b2e5656327171a3729a29c9e56e2c63cac694f291dc62f92d28f2c6f1961c6e526a8770d8ec9594e65e51c994d3e4f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_57 : T0 0x34523926a84426120955e23108803e ∧ T0 0x24523926a84426120955e23108803e :=
  ⟨ck 19 0x191c95e3559517867165c32ee4d165c8d9b23b8c32e72369ca8d9d931729929a78d5635c61e87931fc996338c729e3319b2c658e0f33c98d99333ca961b8d2ec6391f871c36919dca63ca6657269595e54aac8adb28e7c9968d8c67293719ae43972a5b19879c961ca57935933c59539e51c38d1e78b2c8dc9663e498ce649ce7147959c8ce563718f8748e5713b1a92cb64c7f24732cd954e632e5334cd26e52a33ca595cf2338d98e31c36a349af11b72372728a8f3654b2af89c6c98e3c96e54a86d932f31a38ac7c8d655e4d2cf, ck 17 0x3530f1a332b92b33c958d28fc9a2e853c6972f2a8cce5c8e553915e364b18d9386d34a2d6716953f258d949f1a90efc4e469b0ecb8cca679349ccc65c56ae31b2c58d4e971a2cf9191b71aa538f2631b994d3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_58 : T0 0x1a4d58a84426120955e23108803e ∧ T0 0x124d58a84426120955e23108803e :=
  ⟨ck 17 0x35526b1a387c729b1994b27954c9c793392972ca3338d1b874bc638cce4d3e54728d98dca2e6637299372938b559c39527479630d97329fc98ca79519961e363e51b392b1f1994b8ab31e4c79334b1a6638c73c69631b9e532670f196339c26d8f8d4728f25a65727c43724f8d518af30f90b718d670f0e338e72a361b8b4ca6578ad3f, ck 19 0x150ed316715959725a7310fb2a53a1e2d2ad0ee1736465e4cccae5273c69648f8e46cc6b2e4b8d1b4a8bca94e654e58f0ce85b5c791d2653e48d963725994a9ce2b72e54b271b1655652739531fc69a31e55287395e2c71ce1a33730d9c651e52ce34c3e51f0e6265723e1d27943f89cb191e1d92d329c738acac6f2a62bc1b31b723499c3b90f927253b87549c696715996fc68d8d2b916b932c668de0ec6638cce8f2599ca33395b93493879e4c7163718d8d26ec6586cf28d5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_59 : T0 0x958a84426120955e23108803e ∧ T0 0x1ac52ac85e23108803e :=
  ⟨ck 16 0x3326719c998cb1ce49738c7c4c9ce48b94f8a9c3653e2c5c6539c2fc63a3391c4e6793390d65c6c6b170e3e34b2658d4f262e572a4e37c4e539591e0e3c5c65c63870f790b6272f21ec5a86cb1e1c73c663654638dd9319c9c58d9be0e32ce1c2f18df06e1d3827ce8716c9965e346a1bcbf, ck 20 0x318f329c8ec6437719994357931e571656436571f294b8d3348e36f2952e272719579329e193c95e4cac2e8dc98d5a59b1a933c64d658d471f8a567256670ea67c659a28dc6715e33328dac1e51b3e531cc654f2646cfc64b9179187e3170de4b31c5ca36370f932b238bcc63f195a338d43b932b8a71a5b931a370ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_60 : T0 0x3562c52ac85e23108803e ∧ T0 0x6aa562c52ac85e23108803e :=
  ⟨ck 20 0xccd298f1963948ec789e33274f18d92cd92cb199f2338d9381af9516722f196536e1d0b70dbc4b1d47159654e964de529cc356c38e68c772669ca1e64f8d5319ab238e65c358d2e2b71a4cf278726d2b2667298e1b2e331f0e4dca595364b2939c5a794cc6d16e2d5e23631e33c64d1ae3725f0ca72e1a63cc8ccbb16671a58f8c99c8f94c3c671f198b390e2d2f16e543c39c78b170f328f293bc6a9a27297256364af90774994f2e94ad16c9c661cb62b70e94f1a8e3e4c57495671aa6c4b8eca8bf, ck 20 0x567328d962791b1b1538f2598fc8e4d9338ca71a7929c7c39878573239e1c709f2569c9c64bf2472ce49ca3730e794c8e4b3cbc93a534e538b1c571c9995c670e61da35e16994dca5633c9a3a721da37864d71b2664d64dc68d66578cc8e32ace54de3197139594bb262e57198ef1a691e9313cb94c9b1c8ea393c66364d9670e6719666195c66738d38e529ccf29538f264e65e529b4cc366970f25a2738b3915dc98d63e4c9719b2a66394a4f14cf0e7c9591e34b8d6547c62e19cbe518f163ca633f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_61 : T0 0x4aa562c52ac85e23108803e ∧ T0 0x3489d12ac85e23108803e :=
  ⟨ck 21 0x328ad648fc98e934b8f16259e54a9ac4b3b2a78b19c3b38d4563c6b3897271af2668d931ce32c8e4b95c69479c98d38dc6362d3932a678561e3ce1cb19795172f9525c713c5959c8e1bb194d2bf1a63328db1a64cb91ab2aec98e316f20ee7931a98d38c793271d89dc9970e8bc98ca39ba1cbe332564f1cb2b2a678c6ca6ca35b1995651d7298bc69962cd93e1b271386f2a4e3b166e516664f2564f1647466f0e8c5a4f64727f261e4d1b8d31a3e4a5c6c64bc78ab26c6333e2c66c5469e657161f8c363d1636655339938c9f268ccb65469cb29a9e4df, ck 16 0x3525c965670e519e51cc6e1c8b86f23c3633c5f19951b8ca6b243de271ad9543c8e5472e53c39278dca93c395f1a1ce3864bc79558cb2394a7712e57953256716567138738b3e341ea36539ca8cc72f0e9358dbc8e95332ba64c729c67926a393c5968f24d970d87f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_62 : T0 0x2489d12ac85e23108803e ∧ T0 0x699321d12ac85e23108803e :=
  ⟨ck 20 0xc3b2942f8c671f1648d9c5e361cd4c38f26339f0b49c4f1c659798e32361b8f9873198ce7c931e51b874c673949c38e5592cb791b266671a38d8a7c94e33951b1f1b932398e331bca9495b878d2bc56994d30e78d479456f91c6cc67263c4e5ca2df1a5632ae467139cac594bb23647b0e45e31be48e4f1a999c665c4cb8b4f92cc96358cc69338ce2de4ccbc68e32bc999562d93394d3946df29a3255c78d8e32c9c6a8cdc391b4791bca696339709dc660f38b86c73e3172ca3561dc8bc19e54f94c31f166594accf067f0b94ad96133c664eca57941cf91aac5b0df, ck 17 0x39c6372c3a36383b19c8e783f0b981db1a72685ccbb8c538e378d4c686f159c3a7c8b6532b64c65c66364ad958de23c1b2b15de1cf29538c73946b1594726f19c9585de469dc5a4d16e1cab94731a32c678e4f8b2b25c626d8e45f2992725f8cc38f18d499cbc2794b472e70da29e55f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_63 : T0 0xd1099321d12ac85e23108803e ∧ T0 0x1a411099321d12ac85e23108803e :=
  ⟨ck 12 0x318d98d2bc64e1cf0e58e4c97919e30d9c6a7864f25a72ae48caef, ck 18 0x14cc9974aa92d898f32b8cd29c5c5f29534ce6272c671699717ca5933324b8dc66e32b48f1a73c631b1a99c6e46cb1a678cb1e32d26673238f8d1c9c62e8e2f24b63e45b1accb294e9272e71994e56e545d16598f2b0e93ca8e4f2a594d3c68ace56347e34b1b05d8f299f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_64 : T0 0x12411099321d12ac85e23108803e ∧ T0 0xd8a6c321d12ac85e23108803e :=
  ⟨ck 19 0x549c99725a6274e2a635c63caf23874e5631ce472ac965c78a6c5b1a2d935c98e2cc9b38b2bca34b149e5e3e516970b63cc9a954bc4e54e951cf2a366338c9759386b3c6a46d86cd94d1caf18794ccce31ce532cce1b3e2c6c3c38d873c5a5325f1aa572359594b27392e639297387c99344de2d1a5c9b8e53a531719c6e4cf06b365594c5966c98f94c79352fc965272b27926531b93d1a387c8f8725989e72cac6961dc389e7295917933c98ce53f, ck 12 0xd4398cdc8ec1eb0e652d87c638b9338b3946a5ca6337c596594a9c65f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_65 : T0 0x1b918a6c321d12ac85e23108803e ∧ T0 0x37a3918a6c321d12ac85e23108803e :=
  ⟨ck 14 0x58373983d1f31279547256f078d8a70ec1b933e2d238f1f, ck 16 0x6970ec9a7251e25d0cb65f11e1e395654a7263f25a1b0f8d312dd19e26372a99cb9350eb1b19f25961bc1e63872ace32cae54a33b079f1197394c971c629e333e34c5b1959c5a7932a5394c7a561d29f0d33f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_66 : T0 0x27a3918a6c321d12ac85e23108803e ∧ T0 0xd886c321d12ac85e23108803e :=
  ⟨ck 19 0x4d3261762db02ef18772ac93647632f2a349e50f1b13b932c56dc4cb93698d3932f2a90ee352ce2713c647bc6646e332599ce51a7261f8cd2a55d146eb185ac8fcaa665930cee533c2d2678cb8db945672663626cce54f291b31cf192bc58a71a5b2f11b9927c952c9e199c6fc68d1c2d8b9c2b269e330b7caa9c95e54663879728dc5b8d4636c319785ca3f386aad869b316cb0ada6571a6316d9c2d8e4d72931ce2c6b3916dc6664b56335926e51c5b1ab25bc38cc637395f, ck 15 0x62d3b0b631ec94c78d38ab88e792c9ac59964f199bca931e56458dca68e78ac6b1a3dca36558c9f264d4e323b1638cf9163c31f873271c5b0b99c5aa263fc63138f87316c5b26ae523e1c6c9c8e5c87b191d86d8d8c9b1f8b1718f25991b3196f83716ca17ca99f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_67 : T0 0x32aab1886c321d12ac85e23108803e ∧ T0 0x22aab1886c321d12ac85e23108803e :=
  ⟨ck 19 0x4d22ca788bca78d0cee7298e233978a9971ca36339e51aa70e6873e297499e463c1f29c6a663c38b2c5b8b46d29e2cf24ce2795317c998d8cc6b9e4b271971a5354c79f29992d3949ad929b2670f89c70e671abca63478caca3e4c1db9273298f2594b4578d1b267ca638f21e638b8ad2a5e792c9c36178cf1654f239c632787199b9331bf06979589b664d158f2b1ca559718dcb92b158d95ce531c8dc8e53b2a588de5f, ck 18 0x964f0dc5a32e49c3af2713195e0dd0de1b94c8d8cbb8ca74932eb2578a54acba372a870e57f26346c6cca78d951c63725a33e1b0ec9594f1a9538bc47279c8d63ca636529ce159ca6e3551b2e1c9c69f2686d88ec99b6552caa672a719e51d3c662e64d68b663547164f3e5166719a72cc64ce2c7ca34e646cb658e2ccaf07638d945c4cf395361d8ca52d387c663ca39637c3995652ad32a2f8c6c9787527c4e5a43e72952b46676329a5cb2e272c9b27f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_68 : T0 0x12b1886c321d12ac85e23108803e ∧ T0 0x360a5560c85e23108803e :=
  ⟨ck 16 0x165d2a58d728a3731715634ac778b43a6583ce1f8dc4a8f8a69cb95c60d9931bca4acd8e72991b8c59fa3119e1b3c36652b4f19599595296dc994d8df, ck 16 0x131a70b5ac68b70a5d2e651f0d28f89e4bc8e33933313b8e334e49652b26f8cc99c86cf1629f8c70d8e52f312fc6a61c70dac6a78c963cb1e530b70cf0d667ca560d7270d4b1e3633e50e52d4cf11b3c538d2b8de2ca9c659935f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_69 : T0 0x6ba60a5560c85e23108803e ∧ T0 0xd7cba60a5560c85e23108803e :=
  ⟨ck 17 0x31972971a8b62c4cbe49cc9e2cc6c3c5a1d3cf293394cae4e2c68dc5e54a0f3c56655c92f1a4ee534a672a6a62ad2fc95319e4ca71c9b8674567931cae1cc3f22d3898f38b19339c639ca8e358be34661d92af0e592d3c6337c66951cb93870e725539b85c72a4f28cb91b94abc6663b0e3e3332633b19c38d9c3a1b173e1d27272b0e61cbb072d64b9f, ck 17 0xd2394f18f23c2e2e38b2c9bca8d8e539171ab8770b8c761b1399e52d295cb8c731a571a3e2cca97187bc65933949738d2c6987946f1935e1c99b158cf191d8cf24ac5cf83b236c8cba32f18ef24e5932ac3e54e353199e4cd295b2718d6571a791c8ed1c662e728d9364dc8e568d72691c6e86fc4e33a2ab436718ce3395ca668b2de1d4a972b92a8dcb9332363954f1a56398d8d71a5919d0de564cfc31d8d98cc9cb83c65791b4aca70b9872b8d70e6567078ee5326999d2e19ca9cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_70 : T0 0x97cba60a5560c85e23108803e ∧ T0 0x68b3a25560c85e23108803e :=
  ⟨ck 24 0xd31c1b66712ad63253c95e32cc63e4cca99cd8b331b2a570d6e2c6372c4b6788f2b4878d0d6d32f2a2e63723179718c78b61bc2e25cb8e4be41e633c9a9c386e262de478d4b2f258e4b350fc962732a9e29d2b83b4ac6f8724d28db9719c635ab2998b61ce19c6e34d1c663c9f1956271cc3b8ac9678c723ca58cb7e30e723b1a64e595c533970ace7263e51b0e71c1eca6516b1cf1a2b329e49795472f0d8ce2f231c9e5330f1b8b4c73bca94c9b8d43b858e72a4c7e07c963ccf, ck 18 0x31b2c95c66636563654aa3397264de4a99cf0e4ae52ca1dc395957932c6c6d958c99b32bca98719e1d0eb1c1b7949d23e551f0d962d4b88d91f2998dc3c6e58c9cb29c7c6479652b86ac6987c969e532e343b1a3875f2599538cc6e4746b83ad8739354794b274965949d873c663c9a998cd394b26b94e58de30ec9a68f2b86c7332b192c9e55978ac6ca33b19f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_71 : T0 0xd1c8b3a25560c85e23108803e ∧ T0 0x91c8b3a25560c85e23108803e :=
  ⟨ck 16 0x4674719a5b161c9f2351725b895cc9e4cf1a36983972593c78c78d3c88d6e4478d1e4bd838fca19723a2de532e1d1f2526c93b62c63cb8c8e2ce1b2f1999c967c4e278b323671ab91b1b8aa74b1a66c9e48e65c65873ca6c2e4de4a956cca5f, ck 18 0xc571c65c93a33927c6663391e3272c696c39e332371a538dc6631b63c68eca3331d8974787391f9518dcb171394f85cc4f4437c967ca8cc3e1706f91ccb1e54b2b90b91c6bc1e332e23f2a786d1a1f8c9997166c3694f06e2ad63e4d20bc6e3c5397147938d723952ba2c7f0ace2e4ae51a865e171d8d31a4fc989e2dca4e67918d8e3c3367268d98c59f8d31b4a6c6c53956655467295cf259652e1d3338b2c72cb729595862b9e2763794a972f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_72 : T0 0xccaac3a25560c85e23108803e ∧ T0 0x1910caac3a25560c85e23108803e :=
  ⟨ck 16 0x34368d729ca635ca96649e2c6c73c2d8adca658c39ca3b726394ce1c978d1d278c69957caa0e7392cb94a71a5f0e586c783ce1f, ck 18 0x6a8f253cc9661e39c63638b31c539cae2dc66565652762b958d32b1a6732e468f197257c4e358dc2e34ace94cc1b2b95e4ac667329e61c719c9cf0ba92cb27872668bc8ad9729996167c5a6e0b6cb8d1d2c9c9876cbc646ca74e33471aa978a7325396725ad0f86cc664da9c8eca6c58fc364cca78d2b919cae4972b91cacaf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_73 : T0 0x1110caac3a25560c85e23108803e ∧ T0 0xd38ac3a25560c85e23108803e :=
  ⟨ck 21 0x4ac398d6170e7c99549ca77154b92d8e532b1c58f1cc66e529c996c39c6a94eca68cc9e552ca7961cde34cb292cae159ca3c726e51b256c678c72a47ca55c6bc8c3ec33561ce2ce0767791ccb2cb171933634f19a5952e2e56c9972665996651a39b94cbc8e31af21c72a5cb931e2a74a5c3cafc38d85a71e33931b93326393c589e2acae52cf26395932a6de49ccaca62cce0fe1ca6716cb15c9583c65b91d0ff23930f8cd0f38ab1c627c6659473786c8e92c9b8ad91f9464e63794b3468c7c2e5ac96467f, ck 19 0xd32713c71c325ec638b634bc89d9c39590cd9cb0e559e31c658f2e54f0e6875272667872c7193c8d1e2a738d58ad3e53168e722e8cd71b932cb195a7165195f7189653c98db8b48ba6c8cee515c71ac6c8bb19ca9f189e4e1c74b079765196588dce52b1dc363718d872cb8cf925ca558ce31b14b8cfe4a749e46715c61b951b6707653c367c3658d4661c5be2d41b70b7833ca4e7238c7f294d694c9b1e4cab15cb0e3c966994c763c31e62b31af8ca958d326b1ae571a66351b92b9653c9365e345b32631793c83dc9a6652ce4ae4de46c670d9925e478639e5c5935934ce15c6c71719f8c2f25c4e39ca658b4e5c8e52e1c6f2390f8b1ca3e327f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_74 : T0 0x199138ac3a25560c85e23108803e ∧ T0 0x33619138ac3a25560c85e23108803e :=
  ⟨ck 20 0xca728ecab1b159874d1f2a91d919f1a538cb8ae29c8dc61e8e4b2c6bca59e46c32f0b3f0e23d92783e3527196a5e4a726728f1a670ec6398d3391a71ab1979332bc631e1b651f1a361d8d27e3076cb247994e3459f2665c2f8d1a63c39c566466c4ef28d1ce2de46593718b9c3c6653957ca8acce4a59762d64e2cb166e28e59329ca6ca78b4b1dc8d3e49c1bc70e38b1ce2cb89cbc46b8dc8cb3929d72330ee532e8c9f91b49b2a98f139984f652c6c8e5cc78d0dce532cf231d936561cce54f198b592d8dca52e5293b31e34ccb93f190f864af93193792c4d3c336371a98978a3f2262df1630acf8d8d3e32cc698d8b309fc586f2965a59589f1595f, ck 19 0xb171b31938e5571a39387391dca47934bc636863b3c8d8b85c78cb71398d2ab95295c791c658d9f2965964795328f26538d4b25e1ce1cf24e6945b2e4bc6aa51e33794cb198d98cc4fc36998af0e595e2d1b271933c7190ecec693319d8accf1994fc8c3b8d15cca1b370cb70738f1664747e1b17261770e4e7158e79543363c3b8cc9c87cc98d327f0ce4ce30b85f2762c71b25ca951791b3cc31ae3587786c8f21f25319b990f0b7c98e19ce53c90bb6653f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_75 : T0 0x23619138ac3a25560c85e23108803e ∧ T0 0x376a6160c85e23108803e :=
  ⟨ck 20 0x1b2b15c69c66c972919b8ac2c76e26c726794d1d31c6b292ccdf29594b2b16e1b847f1aa672864f0b3c9c639e265b0d9c8e46f8c9ca3594b97163a7caa2cb985b49e4793329c66b925703b8df26872ce1e2d8b41d0dae63e3c4c6e634cb19e5561d319ad8ac370f0f2a636197ca1e8c72637f129d8d1b13e4b85ba544e78731a0f69ca527c4d6cb949b4646e46f2ac962d1ca5dc9171e2db14a9e2e4365e0e2ec69c63f88db1939635c58e358d62b1d3c83e364b2c69c6f07636329e2c938fca4acc5b8d17f, ck 19 0x145c6c6338d8d337196c64acce34e4ca7c87a54b649d8cbc4aa533992f949e551cb2ae2a55469bc764c65745c698a7365e547272972a55f2645c5aa92cbcae0bc3ca92e2935f1a38fc96364d94e47338d364c671cb2aaca789c716c90f599c8b34e598e4c397e531ac6a3c8bc64b39c3e31d1592bc731a2dcab8a339963ca9ccb28d391d38b5f18e4a4f946cc3c3948fe2363c658adc63c4f832ba3cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_76 : T0 0xe0ab676a6160c85e23108803e ∧ T0 0x1c420ab676a6160c85e23108803e :=
  ⟨ck 16 0x12b26f0ae8663d919d92cb2961b4bf12e4e2798c9c6c66398c734dcbc6a568ae3294fc8e953c86715953c99b8d0d39c638d2671ee54e37, ck 15 0x45b19c64b95c652dc991e4d98d871333e469ccf25396551cab954979c62a72b0e2f8365933791dc65871c6ce4746b9437198e729af246e361371392ee50db231f943f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_77 : T0 0x37c4420ab676a6160c85e23108803e ∧ T0 0x6e67c4420ab676a6160c85e23108803e :=
  ⟨ck 15 0x4b45655c932a7c6968d93c6394b262cf90f1c58ecc364d7930cb9cbc9a3c33a32763631ac6cb8cc9b94b1b234ee31a38b3c99bc6632c78e3470de2b3170f28d788dc9b289f26e874745cf, ck 11 0x2c72711e64c7c8e45ce4761a3ce0b3b1f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_78 : T0 0x4e67c4420ab676a6160c85e23108803e ∧ T0 0xdccb676a6160c85e23108803e :=
  ⟨ck 19 0x754c694b8cdc9a64b61ce6532731ca6e2c9c5f191cb9564f1a65a1cb63c38da58c5acc78716b3305ce62be2d1c599c961e79158ec72f26966345b62b4c9a4e5ca5c4b94b39718e93792c5b1937c4b8d5926963ce333838cf236e1b31959a58e1f28b39e28d8f83c38ce72a5a4e3c38ebc598cb863cb391d39469c5a69c69e472751a716ca3a8cd26c9cf10773c69615e42f8df072e2469e5e193971a95972a395e34a8573719992d2e173caa1e70b27b2b91c59c643d72718c78d2f28d94f8b458f2592d65c965965718d1f299316e259c78d3e2b32395b1729476c8db2a684f167c94e6632d8d0f4e317235b22f8cbc995964cdf, ck 17 0x192d8966728cf865ca59ca7c68ce3338ab0d9c978cc7c4663e5a14f49e50d91e3728ea3c2f8565726718e561f88db1667249cb1f0ce1f067a7c58d63629e2c678664f49b86c9c94b499f1a98ae31c7728e6367c6363345e58c59567233a558d4af872b12f86c3b0a9ec9c6471ae549cac9972f14cb8b658672a3967f11c3ce4ae1a789b14f0e53ca538de1b46717218cf396370e2b8c6f83c6c65c68cf1959d28e69273869c6c69be314c7a71b2356e13ca8b859cf0d8bc8f2364e4f14e62b27f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_79 : T0 0x1bc9ccb676a6160c85e23108803e ∧ T0 0x705553c9ccb676a6160c85e23108803e :=
  ⟨ck 20 0x1a33c72a9c398b3c5aa32e4636f196571aa4ca5c99b94b8671b27854f526787293b260de2d4972a71a33f2a39326d8b4a877c6a3c9631b38ad637299339272e4b363350ecc9ad1bf232b9a4e498f13b8c7259e516c64e731f243e4e439c53e3199e465c5b18de32c8d71392762cc6ee12f510f95466bf23538d839c711b4bc6332a677915b46543e64678d24f2c67e2b43c6a5f, ck 16 0xac6cc71b2a5b1a332f0d1e328d6c64be4a5c8af8a713cc9c6663f2a495da2dc6536552c59b1a66716b2ae471995c8ba53c66c678b2a728dc6f198b1e46d293e54acd291f652cac58e9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_80 : T0 0xdf105553c9ccb676a6160c85e23108803e ∧ T0 0x9f105553c9ccb676a6160c85e23108803e :=
  ⟨ck 17 0x141e661d4f1538d9619c6e0ee2b2a5ca698bf1a4e4cce556532764d8d4c6e534b1746783d278acc85e37252932f2ae45b3caa6393bca38d1593e45e1b43a5c36672631e1ae1c6c6e3299f0e4b0dc986e6e2972abc54e78955712e8df2a61d931d0bb30794f13629761dc1b658f8ca331f0ee313c3c6a3995f, ck 19 0x4b4a1db2ac636c1e6594cb8c72e3391a563c37267c69538d96548b635c698f12e6e5546993b07c99c9f15961b4ccce34cc9f1589d394ac6738dc98e4ae38b3392c72c95730d3a78a6c6c5b38cab19ca9c3a38f94ad3138d94d65c9a697c38e38ccb1ab9664ccc6d2ca71565e4725665c569c9e498b6c93ca78b16b29c669a7c9639659326b25cb89b271b0d934f92b0eaca7c61e589e23ccae07cb1437c9e319c39caf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_81 : T0 0x2553c9ccb676a6160c85e23108803e ∧ T0 0x6755b26160c85e23108803e :=
  ⟨ck 12 0x9c5c68f1596c363ca53272e5946b2ec319957899c78db, ck 18 0x14595c63ca8738723bc5c5661cc99e1a58cb70d3b234ce7c998746e2d16cb91cb703e1b2e1d0f132ae93c4ce39f29652ce32b1e1ce54764b91b1b385c3d26e1b2c9cb28e53ca59958b5e2a33c3c8f94b19a473952f0d9c8d97c99934b8e62d4b26783ccce51c65e46c3c72a634f1a66728e4ae5647c83e8d3e34599365c965972997163361d952b393e19a4cd99572a6a58c9f26a395c93476394fc1e195729b2b0f92cab8d306ee49b1915da71a4ad8d496e327c92762de331b1a371b83364e5ca8d9cb1a6f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_82 : T0 0xdd8755b26160c85e23108803e ∧ T0 0x1be1d8755b26160c85e23108803e :=
  ⟨ck 19 0xd16c49e4e23c9b85c9a4d716562af29e2c63a3c99f2a99991cd19c78cb70e634f26471e558c67263e2ca634f952c39c394c65f18e36938d2bca7c352e32b4b44e932f952b21af8b4b19a994f12d9ca998ca9f89c5caa8f0d4e346c67392cf1a65235b279199cc78d30f1f2590dac71e32e0fc89d23d1f86749c38e1d8cfc1b98e659297318f95513a96c633396d9319c5b952a958d3637192e719a2e474e4b2f0d639caaa56653e52593a1b71a98e5f, ck 20 0xa83d719b25954e5439bc951d8d8c9b8657264c7e45b059dc8ec6c58d1785739316999f0d15e34ca59f194ce4cd1a9671b3e0f0e4e4b27f2954b32e8b8d0b87e2c78b4b2786c339c565c69b92b50b15b2e4ab64e16c6f11cc5e1c72e4a78ca727c9698739e4c3c9a725686b91acf1a51d8ca8f3932fc5a5a1ce26729e4ca5ce1c57932715a5b2395c9e3326998c7933c36638dc6a67259a31e651e4d3f11d8e4b6346c619bc99a3e26c359c99c98d9725c68792593e517f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_83 : T0 0x13e1d8755b26160c85e23108803e ∧ T0 0xdf29e5b26160c85e23108803e :=
  ⟨ck 18 0x4c3b26594c71e2e94665cce4b2b952b27caa65652e8bc3a2c56f0daa6534563d8d532b89dc385ccae3318d3c63c9ae4368cf1b29e32b072cc9e0f5c6331e4dc99a61d37193f0e46c99ce534e2b2b2b294ce2ccb94c96cb92b71694dc99594ce332f8729d1a721e394cc63c9778c58e6c98d631f0f94565729a2bcca4e31f1a58ec439d9934b195e346b1b95ca0f8e54671bf, ck 20 0x30d1e8bc3a654c6e26676514e4dc1ee1661d9ca86c6c5aca5f8661e3716c9873651b1fc8e235e176388e65707664cb8d38672f0ea2e333b9199c71ac2e78c71caacc3b1ca348dbc8787f0b1e632b2e5546c8e38dc364b3c6719992acb159f2a9a4ac395ca728ce2b4e4c6b934f2365cf8c6c332b1f0ab94f19876c98e467e2b3165c8ad9ca9c6638e561a74a57c62e86d1bf0d9651a5ca72969578d19729ac98cee32ca7167496626f92a5964786c64b8bc6f0752c94f92c7393856cc69f27831e5c3395655f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_84 : T0 0x31cbb1f29e5b26160c85e23108803e ∧ T0 0x21cbb1f29e5b26160c85e23108803e :=
  ⟨ck 15 0x3171a61f0e33163f2a62ce1d90f19ca7ca52a99b8d265645c6f273931b0df29391b0f1b8ac992cf25e4b2a657298df164ce4e64c7167952b26e195d952d2561b5f, ck 19 0x14b28adc64dca3873c62b98f0e59993593cc65954ca9cb94e551b28f28e3e4ccae164f197264b97ca92d60f1c68de3349ca6c997c6594e563a332e44eb0b2f9c2b94d2b92e1b31cae46729c4f2a32b38ce1ccd1f0d8e336523be32d49a730ea364caf19711b85c9e33b85c732d0e2b3724e1db0c53bf2a87391ac5972a92e4c6cf28e8ce4763e4ca4dc5a8d9c2bb2558d64b3e266c670972ef231b1c1e5e2c8ee4a731ab8cc6b1a6c8ea2da3ce4d92d2b296c361cec953e11dc6ca72b268d33b2a52b964672e61ce52f285e664ccb3e48f1c59539ca1b8cd8b388f8d725953c3596e2c70b731a6363455726f8a9d292d9c99394ce64cdf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_85 : T0 0x3823b1f29e5b26160c85e23108803e ∧ T0 0x2823b1f29e5b26160c85e23108803e :=
  ⟨ck 17 0xcd4654dcc9a55388db15a4f1a97c988be31ce35c58cb962b2cc6c8fc656342ee2593371a8af8c9b89cb1a0bb8acafc9346c7394ac379334aaa4e29f1b16a6555662b65c3663598be4ac372991acf28e5c5917b1a5370d31c78b1f2a938c7f, ck 18 0x32c6709e71a3c8d989acb8c9d38d189e3caac33f03e5386d9932b39329c978c39f2389e5863e47330ea3538dca69e4c99c9ca3acb1b1561da314e6cc6978ab328de4c7718e945e4d23e4d1cfc658ccb94c9c3638f19678d1b19c74a64cade1d28ec32f265958b2d33278aa5c6ce4f168a35e8c6b16e34c3713bc1e4b39650e9e4d8a727865c63f94634f06ec6a6265cacf294d926b1e54a6e931526f2f28e556631c87d921ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_86 : T0 0x1bb5249e5b26160c85e23108803e ∧ T0 0x3733b5249e5b26160c85e23108803e :=
  ⟨ck 19 0x2969c63cb1a3968cc6ca3a8f2b871cc6e1acdc9a58e2b8c6cc66952e579591cadc15b952e651ad4712f1e28d9570ccb86d9372598b1e46cce3438dcd2f1386ce1ace2b2635ce2b0b96b2b19b2fca59a53259cb2962d7151e91b970e563e4acc69719338d2f098dc9b2e4b91cb2ab24ef233641cf97c09d9e34c705f439367907926ec9931f25a2d38e37182b7f0d0d9743e3518f946ca70dca66666c1e7298b1ee4a38f256ca953949b7246b8d955652b174f12b1e2c78f196553b9456ccc70ec89b9f, ck 19 0x46c5992d3c363713623c765515c9c995d28cb3d65467193971958b583f8d2ccc9a3b253a1b1c6e3f187a63594b4e332e507ae546b935436728f913b18c78f1a526d8d8c3af0e316d9e14e33cac6b24e4b58cec1b2e5c687f18b94664f19e526ce29c3678d2ac35872b9c728b3b954a65237b1996558cb8f1a32965dce2658f0e9331e5c32a5b8c7cf294b89e5194c73c7873266cae50f0e6709d9e4c65b0e594f0b593637293e2c672b321e5c39398bc58e92c9f8b53319569c68e3926dc87ca9a5e468f1670e70e90f1ba439f24ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_87 : T0 0x2733b5249e5b26160c85e23108803e ∧ T0 0x1be1249e5b26160c85e23108803e :=
  ⟨ck 18 0x2c6c599caaa8ab62b2a74666cbc6a1b273950ed8adca631c59e4c6c7952c6a564d395379529a6ca94e52dc62d8cd198dc693e4c9d3c998d3935196972a7c69f268c71e1c6b18f1992e3c9993e27329cb8cd16731a794acc725ca3cc3664cf192cf94cb499b1b27258ca5cb63c698ae59b1a6f155952ae518b2f925ca63497c61ad78c6c6e28ec67946ca63718d71992c1e785bca3633333c6366362a64b72e51a2b3f0c37a79543ca8e7159c37261e4c9f2b18d1e8cce3e0dca71c564f2b0cf22e474b8c6999b19791c772a8e32a95f0b8e4c5af13a5f, ck 20 0x191f25ca723523a274f91597634c6665c9b87437161ce3338cd3c18ed954cbc93626a39e1c39b18e67e325c58af2599c2ce4e57c2970be594b28cf28de3345c34cb4678e54b4f28cba198b9cb79465b0e68d4f14e78b1cc9b28d64c7c63c938d936594a78cf2a195794761ccf8d50b25af30b67c1a718f8b195e456e437178d2cccb14e30be364af1543c7394f872d2c68e9593ca7918eb1b15a5f0e54a747269e52371563595e3464d3e1c9a725aca6a5e543b31635c594e4b4732674e52698f2f26993319c9b91d32f8b199326731e4668cf2636376378a931adca6558a792f2336314ee594b378c4dc4ad8d34c5b972595c66989e3467f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_88 : T0 0x639763e1249e5b26160c85e23108803e ∧ T0 0x439763e1249e5b26160c85e23108803e :=
  ⟨ck 14 0xdc7233c4e1ccf24a329f93c4c98d97394cc7287ce50dc8ef198d6721d24e59e4ca59c9ce4ca9993c992e63c58f278d30cef, ck 21 0x2672c65cc632387db2933398e42d99c9ce5932c5671f159a34714f2a8f2a3e2c9c5b0d9cc634ce63c6632731ae5729b8d4c6a361ec95cf0d91b9650d8d38f3c2d8ac5772664e5631938e8ccf196c99c6721ceb9349b15ac6716c65e4671cacce50af2c96cc96647346e4b2d25658e3c965636e33718e58d2b6562d3e2cb48e353994e2d2e54c3dc8da719e346662cf24cb2e3f28785cc647e2b0eca5b168d1b94f1399e3338ad0e3b298e5c6a6363333c63936785c6cb1a57259b28e5394c5b18f946dc6a349e58c719c5792b78d24e7166725ca8c7c6658dca362c65c729e7c94e15e2b28ce4c6cf8d1ca46e1f62c5b178c3b2ae5332872cbc646763c665f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_89 : T0 0x704763e1249e5b26160c85e23108803e ∧ T0 0x504763e1249e5b26160c85e23108803e :=
  ⟨ck 17 0x49992f09b1cc7caac8d29d952ba31b19c9cbca58ce31e31e34a56349f1bc32ce5235b24e78d531b8d13947ce545a72568d3391b1a9ce2cf26996335792a6c99658739c2db2594b2ae92f0e6334e378d1b149c66e6c6999ca57c279629e18f8c9385d656c5a3e2c9ca3679472a958f299724b9713653978ad254e319b93633f, ck 17 0x332ab2c9c3a2e5319c9b8761b28d992dc9f191e4ad38e929c9a6b1ae4d319726f22763329e474cb265b265a32c67865b3c9a94b93664b2e37258e5e54b3323cb8599c54ba3971b1a46c95b94b729a53393631bf23a3654c8d3c8c78d699c61b8d98d78b1d2c3349a78e2e2397192bf8d4c6ac16e526e330dc3c634ee5338d3e531cac689b393c3a36716a47527729995a2e531a5cd2b139e5319a7e332c4f2363ca658cc9a7654cb16395e2cb32c3a58de55199d198cf0d86cab63e532f1965394c76546c93671a8ce47e1d26cc662f234e1f87269e32ca4cf27f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed0 : ClosedState 218 (red0, blue0) :=
(br 62 (br 94 (br 76 q0_0.1 (br 84 q0_0.2 (br 77 (br 90 q0_1.1 q0_1.2) (br 74 q0_2.1 (br 81 q0_2.2 q0_3.1))))) (br 100 (br 88 q0_3.2 (br 84 q0_4.1 q0_4.2)) (br 88 (br 58 q0_5.1 (br 74 q0_5.2 (br 90 q0_6.1 (br 122 q0_6.2 (br 130 (br 34 q0_7.1 q0_7.2) (br 138 q0_8.1 q0_8.2)))))) (br 76 q0_9.1 (br 91 (br 124 q0_9.2 (br 118 q0_10.1 (br 136 q0_10.2 (br 130 q0_11.1 q0_11.2)))) (br 79 (br 118 q0_12.1 q0_12.2) q0_13.1)))))) (br 64 (br 70 (br 92 q0_13.2 q0_14.1) (br 74 (br 122 q0_14.2 (br 102 q0_15.1 (br 132 q0_15.2 (br 52 q0_16.1 (br 42 q0_16.2 q0_17.1))))) (br 76 q0_17.2 (br 94 (br 77 q0_18.1 q0_18.2) (br 100 q0_19.1 (br 88 (br 50 q0_19.2 (br 58 q0_20.1 q0_20.2)) (br 91 (br 124 q0_21.1 (br 136 q0_21.2 (br 130 q0_22.1 (br 148 q0_22.2 q0_23.1)))) (br 73 q0_23.2 (br 79 (br 124 q0_24.1 (br 118 q0_24.2 q0_25.1)) (br 124 q0_25.2 (br 118 q0_26.1 (br 130 q0_26.2 q0_27.1)))))))))))) (br 66 (br 94 (br 92 q0_27.2 (br 72 q0_28.1 (br 52 q0_28.2 (br 32 (br 107 q0_29.1 q0_29.2) (br 42 q0_30.1 q0_30.2))))) (br 100 (br 84 q0_31.1 (br 74 q0_31.2 (br 54 q0_32.1 (br 114 q0_32.2 q0_33.1)))) (br 70 q0_33.2 (br 91 (br 58 q0_34.1 q0_34.2) (br 79 q0_35.1 (br 73 q0_35.2 q0_36.1)))))) (br 70 (br 92 (br 94 q0_36.2 (br 88 q0_37.1 (br 118 q0_37.2 q0_38.1))) (br 102 (br 88 q0_38.2 q0_39.1) (br 72 q0_39.2 (br 52 q0_40.1 (br 122 q0_40.2 (br 132 q0_41.1 (br 142 (br 114 q0_41.2 q0_42.1) (br 12 (br 162 q0_42.2 q0_43.1) (br 152 q0_43.2 (br 162 (br 107 q0_44.1 (br 117 q0_44.2 q0_45.1)) q0_45.2)))))))))) (br 94 (br 74 (br 72 q0_46.1 (br 52 q0_46.2 (br 32 (br 152 q0_47.1 q0_47.2) (br 42 (br 152 q0_48.1 (br 172 q0_48.2 q0_49.1)) (br 12 q0_49.2 q0_50.1))))) (br 72 (br 58 q0_50.2 (br 42 (br 52 q0_51.1 (br 16 q0_51.2 q0_52.1)) (br 26 q0_52.2 q0_53.1))) (br 76 (br 52 q0_53.2 (br 142 q0_54.1 q0_54.2)) (br 68 (br 77 q0_55.1 q0_55.2) (br 84 (br 73 q0_56.1 (br 71 q0_56.2 (br 69 q0_57.1 q0_57.2))) (br 86 (br 73 q0_58.1 q0_58.2) q0_59.1)))))) (br 100 (br 74 (br 88 q0_59.2 (br 86 q0_60.1 (br 85 q0_60.2 q0_61.1))) (br 58 (br 72 q0_61.2 q0_62.1) (br 50 (br 76 q0_62.2 (br 68 q0_63.1 (br 72 q0_63.2 q0_64.1))) (br 54 (br 98 q0_64.2 (br 114 q0_65.1 (br 122 q0_65.2 q0_66.1))) (br 98 q0_66.2 (br 86 (br 42 q0_67.1 q0_67.2) q0_68.1)))))) (br 88 (br 74 (br 96 q0_68.2 (br 93 q0_69.1 (br 95 q0_69.2 q0_70.1))) (br 58 (br 69 q0_70.2 (br 71 q0_71.1 q0_71.2)) (br 86 (br 50 q0_72.1 (br 34 q0_72.2 q0_73.1)) (br 78 q0_73.2 (br 50 q0_74.1 (br 54 q0_74.2 q0_75.1)))))) (br 76 (br 118 q0_75.2 (br 91 (br 130 q0_76.1 (br 136 q0_76.2 (br 124 q0_77.1 (br 115 q0_77.2 q0_78.1)))) (br 115 q0_78.2 (br 121 q0_79.1 (br 85 (br 130 q0_79.2 (br 124 q0_80.1 q0_80.2)) q0_81.1))))) (br 91 (br 58 q0_81.2 (br 118 q0_82.1 (br 124 q0_82.2 q0_83.1))) (br 79 (br 124 q0_83.2 (br 118 (br 28 q0_84.1 q0_84.2) (br 130 q0_85.1 q0_85.2))) (br 73 (br 118 q0_86.1 (br 115 q0_86.2 q0_87.1)) (br 124 q0_87.2 (br 118 (br 28 q0_88.1 q0_88.2) (br 130 q0_89.1 q0_89.2))))))))))))))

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

private abbrev T1 (z : Nat) := C (follow 15 (red1, blue1) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_0 : T1 0xde2bd42 ∧ T1 0x1a01e2bd42 :=
  ⟨ck 16 0x1319c564c69d1ac98e57165af1856e19b23aca54e578ccad8c5993c8fc92c72e4ccc794d14e371a3b934c5b1592f2b8d1a64f16394ae4f164ef2a2b39872ca0f72729a39e30f0e37196635789a878f2bc2c6e4723e50e4f19cb86719b2a6c997195793330de48e1af0f23636e297294acf2c5598b633c3664d95c3365719946a5ef, ck 19 0x458ae4975931cce3473c5a4ba4c3cc93930d9de271c6c2727c3b8d1b2c9c4f86ca653c6b23653b11de4b2cf14e564b623635c517978c9c279cf21d94b338672b189f857074b98cdcaa69e50e74670b8d8d59c4e39393c698e33f1a8785b2c97145f86b18cf0e9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_1 : T1 0x368201e2bd42 ∧ T1 0x6c068201e2bd42 :=
  ⟨ck 17 0xb5319478c970e8d8ce1dcb91c1f1bc94ad1e8e1b9466c74992b726e386c39f2345ce2e30de471e46c8ee3251d9e1c65bc6362716672958f84f153d874f, ck 17 0x9b2371c6392e1e5c46a71b9518f2f0d8dc54e7288de2c6e2c6671f215972b64bc92cd86c634dc78c78d48e4f18b8f89714ef24c5ccb855635c63722bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_2 : T1 0x194620c068201e2bd42 ∧ T1 0x33014620c068201e2bd42 :=
  ⟨ck 18 0x11ca638ccb8d85f2651e168ea726365e19c994f1a4f1b8cac98b7c698e323725978d3198ef198d94e32c6571f0e98b3295b33943c34f86f, ck 11 0x143c694dc938c9e2657c2b8719f24dc9a4b86d48bb919c9acf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_3 : T1 0x23014620c068201e2bd42 ∧ T1 0x198220c068201e2bd42 :=
  ⟨ck 18 0x134cc398c7294de51c9b25e2b4b28f191fc8d8b193e1cb2619f8d319a0f70e351e370d999f19960f49a533c5157870fe385cf29651b594cd1b83678b463c8f193c79521f26cca2fc96499746638f8cac8e3781f19c394b9e2c6c9dc9391c5e33651d9264f16c956e419f1b23a9791b1b468b5e54b1ac68e4ba4c9cf259358cd87392b946c59bc993871d8e2e34749f2634b46b2b8d2cb38750ba7e531accaa4ae719992c6e3457278d1cc5635dc9954c94be8cce3329c6672f295874d86cb86ccf265352c5656e4b8cd25c633f8a59cc9c59d2993928cfca715393a4de1c9b163c565a26af0d95718e4cb2678c97c38e539329b38cd3c693a3472e2cac38f3f, ck 18 0x31b28b5b25933a948d93758c9ca53b58b70e356338cf249ec5a87956173459bca58e332f22b64cce332c997191d25cf8d3331a9c668cf943670eb97⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_4 : T1 0x118220c068201e2bd42 ∧ T1 0xd90bd42 :=
  ⟨ck 20 0x14a9c96719a58b2e47276469c66f1953993272e4bca87319b94d2c99b2aae1c9cb90ecd2e2c4dca6dc998c67c472b8d8b43979646693cd0d875c8b38d8dc99e2d329937265c94d874e3b26a5787158d315e3c6959ca85ce26bc68d8b3993e4d12d9c66c3b92d0d94e633ca8e28f17b28d96c9a4b5a2746ce4b2e34f0d998e61b399c5a54e3726338d7c643c6b9951d15c65998d2795c5b94c61ce47721b953c65e4667269e5269b32981dc6c3d13947e350ba78a39c33636caf234b92ce2c9b8c6cc39ce2a539ca9e721b2e8b16e38b07c56372a5e4c9c53a393c9bb079a1cc78d949cc6999c9bf, ck 18 0x15463ca5b2ca99654c6b16d972a1b9951a59dc9ac66646e9362c71e1b2c87e53338cc1bc38d2e43f25a8b91ce37c9960dd3961cd0d1e71a651b19de2d455b1b1789c6c36c697466397c358749c3e469c91f1e2c3b0cf26a95bc2b66233663d08e6cf0e5787165c1ade19cb2639a33c663659f1878cd8d2d299c671a53e34d1728f2585716e4b1f2729994d995e49cb1af⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_5 : T1 0x1bb190bd42 ∧ T1 0x6f9523b190bd42 :=
  ⟨ck 18 0x11651e3195f233935b229e90f4f25a3a531979715a1b2b1b8ccacb15a532f12e5272c4e729935e2d4b31f2329574e471c7c6346e35626a979516564f92cb1b18cf2bf0cae4d2cad84b8d30e730ee4c964ec94f257970e87c8cccce4b30e9c9b86a4d7f0e4a3c78634e177236538e5332a9f19339e328cf3265e333457165946f1598fc3868f83c7139ce31b16728ee1b19e4c398d239f2478e53c32e21f25f9165d19c2f0da5943b47c649e0df0760fc5a63e1993caca51ab8f1b2b28731f86a6523f28d61e36372a0dd964f92cb0ea3b15987a2b1bf, ck 20 0x4e38cd6cc31e94e3951d92f18d630dace332e1c6b93271663bc98cd6517724e1d1e1a3c39cb0bac694ce55c96a6336953c1ce6728e936361b1f8d2a6c9b4a9c6c58e4d93e5242b6f2c933bc6959594e2e3632ae16d8b49cd2598b71e534bc87194c79794c59d2c1e6f0e5946ce23c599e4cb29ca9365ca6568d58b4f2398d8c7e534671996c964e2a72c9a72f1663394d8a6cb7925b1a9cb49964c719e3728573e34c8e9c9a34f2c8d8b62973ca5952c6cf18cc5e632e31b92cd94c673f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_6 : T1 0xdccf9523b190bd42 ∧ T1 0x9ccf9523b190bd42 :=
  ⟨ck 20 0xd4a699727256994ce18f1991cf18e9792c6c8e13f15669a4cb58aa73c9a5e2c6c99e2c938d85b962b3ca987236e1db13931fc9589e317c4e28f2b8a7328b96538d78749993b918795cb953197319478df, ck 20 0x11b8ab6551b19e5298fc69529cb949b1ca786c4f116e4b971a47f13994b6547c8e498de936465d0c7e51c3c3e0f31c59a364f8b1b26991e39331f078671e4bc67ca923e4b2a5e4a56cb31e59295965731e4cb2993726527964b17cae4b1d0f31a5c67868d6725c694dc54e23dc64791bc1b1e4b6e1ccb4acc99c664e4cb4b92b2d9327c8cc78cce345f191e32b467b19586e30ece79305ce62d4f263893c9ca8cf8b18cb65cbc8d8cb923771a2e5644bb495d959515b0f7c952e2b38ab94d2a6364f2651e3b22e7199e46c74c9caa723a45e371962d8cce2d5e53328f172f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_7 : T1 0x6e6523b190bd42 ∧ T1 0x1c156ce6523b190bd42 :=
  ⟨ck 18 0x34c9a2cb97264cd394cc64f272e46c9c97c61cb8ccc7178d2e26c6cf25959255a5e07d58771a92b4cb4a7951727296714e8e554f92c573458cd8caee4745c96bc396665616d9431e98cf94cd2c5670ec6965538d3ca4d96358d275e0f0f1989b4af338c9caa64fc30f83caa358d8b937a50cb9c8d9e31a8ce747c3a56513a3c8e2dc8cde4c99d27945c69599d8719873c8dc3a3c8acbb131f0e4c674bc933197952787e34273b1ac9c9364c9bf, ck 15 0x4699c9cc68cf0b91f0d1727943e31c6372a8b64ef18cc4db29a393724f2e52b5139729a5b1652f2638b8fc8d498e71ae3619b4a4f2f12731e31d64713d391d6478a5c6e19e0bd7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_8 : T1 0x37c4156ce6523b190bd42 ∧ T1 0x27c4156ce6523b190bd42 :=
  ⟨ck 19 0xc6c99c6599c39c4e94d8cf293169ce31c72a6e4c8f1e23c3ca371a7c3a4e49ce551d0f0e59c369e299c9719e54b24f153e326c70e7c6955332ae48b791b1f199396992b543aa338f8cc93d14e63789d256c7265691f8cc6c49f132bc8c769e17189f29f18a72873b1a3a3729e32c793274ae32cf16a2972cc1e5e472e1d8ccc33ca8a763f, ck 18 0xe39b2b44e4e4c7b2c969394e59899c9ce4d1673c664f295632e663319cab91731c7c61d1e2b64c9e439c57931d18d9c6a3499e1d90ec5c6f0d36663271e46d90f5e531b351b1a5995c1daf2a3349e4e165c39d945ca3987b269c6e0f2b16653c2e4db294e46c572e54733871a3587f949aa6355179328f15bf1526c6e1b93338d183f293a378d19538b3cab8b2725e54ce34c39c5945b873564b314e71bc98d38dca999e30e8f269565346caaf2658ccc9f0d98cee4ad4ab2ab22e457a3c96b0e664766f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_9 : T1 0x96ce6523b190bd42 ∧ T1 0xd928842 :=
  ⟨ck 16 0x1b0d9c1b38d6c6661e392dcaa4e33c4ca99b8c5a72636364db198ad8cace36467e0d9c664f2678c47cb119e56571e33331b1ca663591bca531b8cf2a23cbc8792c98b5e4cc70e8ff, ck 18 0x24cae51b8cc7315cbc6194af8ce4c8e473c3c3961cf8ab2734559598cf238de332a64f1a794c1f293f166929c3cb18af19a3c3658ce33e4645f83c6a5b29e33328f12e4cb934a731f2caf196518f22c6bac9b8cc739531b866c72c8d47873f139138f168be26972c6b0f8d2a9e31c9b1c6e533261e731a56371638cd8cf19565994b2aa3f0a71b9986d9465b1f2a2b1e1e53962c6c61f88e72c67f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_10 : T1 0x1af1928842 ∧ T1 0x711522f1928842 :=
  ⟨ck 20 0xc38a71f26e523a70eca98e578cb09c76786a594cc78d33c58d1cf0d8e4ba5f2698c79651e5592ce551c71ae2721b8ee318a772ac69399f0d2399cc9659c586d92e3654939e578c6c63b85b27c49cca96c9c61ccf283f0db918dc78d265f14cc999659332bc68e4f26c538762cf18cb19c794c774e51ca38e5654c672b8cf18e594b65ca570c9cb959651a5c67c663595e1d1b2a9ca72995972638e346c9e4c71bc9998f38c9d0db0ce32d7243f917194e326cbc387547986b46bc4b87630de531c6bc8959d0e6e1dc38cb83718d5b1d952b1e4cca68e8d97f, ck 17 0x4cc69725670e93c661d89e349c659794b1e472479715a6553f22723ce3626cb91ca9c6a4cca9e874f91d26c6a875929f1b16539334f8a74c9a38f28ce559439cfcaa4e393629d87271e2cccb0f329694a72e526e3c670d93617e34ca72963970eb327955329723a4ce25dc4d2b94e5972a9362b2ab92ab2df1a34789c6ca715b0e633a5e52b163c961ee3262f2599f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_11 : T1 0x511522f1928842 ∧ T1 0x2522f1928842 :=
  ⟨ck 21 0x6a9722e536c99a534af24ce923e5951c4e739522bc984edb24b6c58d8d33c69591b4e5728d631b7c0dd306d8e8ad630cf7190e97c4e4f8b49c995b0d1de4ab12791c3f25b05f8b46c99cc395f2a3694d28dd934ca94e35c5638f0d942ef837295c93f1634ab94c58e54f8c8f386cd2c617b2a2e8aa95c9e19cc78b0f1793c0d72c791ca6b931f81bb1ae1c8f26c95651e8c9ae432e5f0a937c6638c6c6f9468b4b92727c9599c93393272e35c4b2d94ae3364ce34ad39371a9565f, ck 18 0x514f235c93394e719627199f0cb8b5949bc99990a3d919c997c6ac99936f1a52a338e71d1e2e2cab0ae868fe1acc3a52f1f139651c8f9465e1c56791d46354e7163e548d9cd192e3c988db1a393e2fc91e36543658d7869e334a6c8cd3395528fc9874d91ca7972595794b1b46b2933c53652b8ce59926dca6e2b215b3977⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_12 : T1 0x1a75188842 ∧ T1 0x6a55c275188842 :=
  ⟨ck 18 0x3310fb18679c9961ce4c3e4b43b25bc3a4b986e28d566c959b16e2597729991ccb1a9e32a5792ce3c68e62d1b38d9868de364b1acb8f, ck 16 0xcc72a563571a635863744e91b8f8c96cca94af16971a27e474ab193c6c6f1990f36516ca5f1a918e597195e548ca7e1b1bc69319e3132e719e0f38ccb1f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_13 : T1 0x4a55c275188842 ∧ T1 0x6cc5c275188842 :=
  ⟨ck 21 0x5331a3954f2a358c5f294b3953163652dca7c564d865c9cb8ca9ce57186ce319c8f86726cb1b18d726e227c6e5317268e64dca4dc91c6ce61b7951d19cae31a3972a4d8ec2d99593ca8e67c325e692ccb885e3972b2649ee439ce5331a8be3318cab8ab71a52e372538a3f0d38b2e319c6f0ac6ac59e6c65995e0f2a59963b21cb61e33c478e33e34ac94d83e5ca565a4bca56724ef0671b61ad8b34e49d3166c5b25b8672395655c655c5a51e78c986d3c5399c3a4c6b972a4c7958d544cae62f7926632b2d8bb2936c319b8c9d1f0ba856764cc663ce51be1cc2f2943ce38f21789c5b627c8b659271e4c7f0e4c7a55350ee2770e6634b12b9e5529f, ck 16 0x3511e371a43e0e7172325e7ca68b38cb94c8e1f0e3a1ccbe0e3f2506e9b8c3633c3e4a5ca91dc4738df0c9c63ac52e4e56572665790e2719d836f38c3acc94969cb8dc45b5394f24f866c6c6f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_14 : T1 0x1b1548cc5c275188842 ∧ T1 0x131548cc5c275188842 :=
  ⟨ck 12 0x54965b1a58b46cf238d5c92785c69378b62ccf1a3646e34b2565647e49c8e671f, ck 20 0x1ac4f2595d21d30de32c794e51c5b079e18f07933e316594f13c3a71a3ca8d926a782f1c69a7e4a71acac65a865e327195e49cf15a329f8b471a51a1df139ca3931e3c8e3a468f3631cb1e1b78cac665c3662c6fc5a4379392718bc672aa35c26e72634a2de70da58e5591b16673c95585ccb8ccade52cb076d8d0f1b149d89c6b67c64d270ee907995e299596793507718d8e8ce54ab72a389d5971a63664de0f29c3329e3c56a549f92717323a56475c64ce2dc928f3788f458d95724cd93ca35ab15478cf0d391e53469fc50f838f2e0f3890e3f30d26b8f85a1d1bc598f0e18f0f7391d31a345b72c59f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_15 : T1 0x1b1148cc5c275188842 ∧ T1 0x34a31148cc5c275188842 :=
  ⟨ck 14 0x3499b12d8d8f18ce51ce3671aa5363654e1972964cf0e36709f83b239c8d4fca8e56317253e530d9ca68b725a6367389737238780fe5643e516c672a8b4f85d7, ck 15 0x4c87b269393728790cf71958d165978c9e0ee19c9726524fc62cca73c598b7c691d94c3ae1732ca1ec634f16a4e2f93217c8e5f264ce31788e72b15657231e4e8b3791674994e5731ae168a6f1873c38d94c5f95069c69e1c9af2561d8c717c9931c678c67938e35707a5965f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_16 : T1 0x6f44a31148cc5c275188842 ∧ T1 0xdc8f44a31148cc5c275188842 :=
  ⟨ck 16 0x6cb156c50bb8d33926d9361c4f0d62f16b26359792728e5331db268ce4e5b1938cf238df19a4cb643b2c36578a70f198d8f86cb34e1b346f, ck 19 0x123b4ab1938acc686ce33c68e64d4f21d92e5537c364e1b0cf169b8ab2a4ba4c8be57c64b3863e3c1ad87394e1d4d5383dc38b8ca338f1638956e51bc1e5646cbce54ac8d8c972729b954b91ade2a4db307a37c5a392d3318f236e468dc59cc36565c3873670e3327933c5a6358d724ca7949972b91af88b707893ce8c74731f25992f1951b2e678c6b1cac63b2c339e0dc8e43b39c3b8b324cba6ca529c717ca8d38f2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_17 : T1 0x1c51c8f44a31148cc5c275188842 ∧ T1 0x1451c8f44a31148cc5c275188842 :=
  ⟨ck 20 0x334d49a33715983b94d90c7c67955ca5a52a73ca648d9cb94ae238f18ec9746ca52b9b15a395c7c8ce1d874abc63938a732dc32ce632726e439ac46e5a7294e4b79318d933391e33c53587371a35c8d9e14e933c9395c8d9b24e7c1e954c72a68f8cd162cf1ae3518ec3471ae63726ae4d0d8b3934939c68dcbc4e394b2c8d2e595c996e3493c578c6a765350e3b3e33197299b27246da370e67c58d8d1b8c1f0d8f21f94b31374690fc8f8c6c65391ce34b9c8738c6cef, ck 21 0x55cc69614d19f970e84dc7c632ae4e515633cc98de299cc33472f1ab286c67b95498f2159cb8b2e3e4b29c66659635c39533721db91c6725ca646b8e34dca8f2a592b8ce9198cf31b929c64f279327c564e5c392b1e46729c990ed394b9c397930dcc65b196789d195f8ac63c3638d31c63f294e03f28dc387b8cd1b3c9a4aa738c71e54732ce30ecce2b3c9a51acb29b199e32e317257253f1a478d6394b3152e1ba55c959e349b86a63c9df1694d393262b2b94f298998df238647c6f8c970d6629c637c191ecc7e34b0ba7295989c6ca789c9b3c6c0d9e9c1b95659f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_18 : T1 0x6e94aaf1188842 ∧ T1 0xd58e94aaf1188842 :=
  ⟨ck 15 0xb52c6726c638d64ca4dc5e86ca3653718e7c9a655264e5c796c26e66391b2e58b2f0e1e331b651d1e328f71a58370af926672397836718ccf1f, ck 16 0x43aa372aa64cb11bb9517076723991d97c93a1e0d8f26397c3a32b319b92c56e438ab1a3bcf23a36591c65b1e544ee2c9c4b9965e27393316c728d9f264e528dcc999e54a571ca599ca4be2d43c8d65c5b297946cc6b253c94b2797c69a0f964c9e316591df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_19 : T1 0x1c4158e94aaf1188842 ∧ T1 0x144158e94aaf1188842 :=
  ⟨ck 20 0x9cc9cb23c692732e1d635c9994dcaa66943978b4992ece355c61cce91d4e0e6758764b47339ca2d4c9d83749a5e52b2b26c6e32c7c9964b9631a9939732e4ccaa6c4e716a52e634bf19993364aa745c4ecb915a9ccc8d32b2d665e51353ca364cf1589d8d2f92ca6b29365c692e65f18d98d8b4d3874a59789d4cc38e72c3e4d358ccab4a57c638ccb8d3645cb8e4cd18bb2b0cb9b07a78cd0eca5c9e26cc70b6597466c1b2b178a9ca6792cbf0b2b653278b327389b19695f, ck 18 0x1331a86f2478b491bb26e33c8e3871cf23394761cce54732e46728cbc365cb8d46c6c86e738cce31c72724d9658d2b1af1a3e4cc6c8d970e931e38b13caf1a7c519716ce24f1c8e72671e4cac652ee51a726c6e2c9956cc62ce5c9a99593c687e19b1d165598b459e534f8d3193e1ad269ca272bc998f16946d9c5bc4a65c6acb8d0dc6a7932c739263947c16d947c94e3722e657931ca3633c98f2aa3726931b9e1ca4b1e1f272a38e6f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_20 : T1 0xd4a904aaf1188842 ∧ T1 0x1b114a904aaf1188842 :=
  ⟨ck 16 0x149724e8cbc9338cce4c7958cca72e1dca66638b31e53437872c366cf1a9331aa5cae31c65c67949d47165f1b164ce29726c594f28cce36b91978b30f1f131c9ca69b91d8c78ca46e2dc98de549c5f, ck 12 0xd1b192c1cf61b3c9a4b8ce54e43962cb27f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_21 : T1 0x13114a904aaf1188842 ∧ T1 0x1b1530904aaf1188842 :=
  ⟨ck 21 0xb332ca9ca4ce37195a4771a363a551b939519c6e571651b89cbc9a645e33631c59e6525991d8cccb86c653cb26729969e52ca9f0ce92f25646719f194ca7e44dd23a5c34f2712ccb4ab93926f262ce5c9a1599e5358731c6559f8959d1c3b3269363f23656346631f9314b923725bc3c968cf874784b664cf3198e54959c99e5371993865729e2c6e529be4cd1ac9caa591b874b29e5551c7c64ce724698d38cdc9a5c56b8ad27ca598d349c671e70d0f8a59c6e1c3a63c6d856cb193f931ac949f26638c6e33f134e4e526d6459cb31965c66c959962e3c879c6a956635364f881fc5c38d3652f8c590ef1a7191738ca7c8e87b85ac4763ca2d662cbf, ck 16 0x15ec691867707665794cce2999b2787263cb651c92f0e19f19e3465707c63c8d663f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_22 : T1 0x35231530904aaf1188842 ∧ T1 0x25231530904aaf1188842 :=
  ⟨ck 22 0xc6b49a6c964d8d9b11ee332749cb8ab61ad0fc471c995e34e3469365555a2ac4fc54b9347c958dc7949ac54c96678b4aa5f943f063ce4c598bdc8ca6e49b8d1c67873330e371a6c68f8c9f, ck 22 0x1c749c8eca51e390f28f29ce349562dc8c8f2c5e31c95fc369aa5934793156e554b16b91c74c571e4d4cab23ca45e64d645d7286c2db25e29d49f2998d2d90dce535e54d32a67199391f26539339315cb946f158978b641b35c1da35c99f945995c6c0f635c6875ca5964e1df2662b2b876326c790f1d15b1983f1a4da3c9a7943a9594bca5725c3a179e532387c99c68ac3e352f2583c8cf92ad1934af1b19558bc5fc661794ccc9cc78b1cb28e1b278672e78a6c6369e29a5c26792cf1a96630e5b8e1f223c78e16fc3a4790af92ce2b1a387997199c918ce4bc678f1a36387f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_23 : T1 0x340a9130904aaf1188842 ∧ T1 0x6f040a9130904aaf1188842 :=
  ⟨ck 12 0x4c72cac39722b3c985d721d1e2e64d18ce3327c62e2bf18ca973964c3c3b28ea78d1f, ck 17 0x1315c39c9ac9ca38ac791c746e4d19f2660bcca4cbcb2a563e4cac358e728b8f196782f19951f286738f131d873e1cb4632e7193c1ce58d86d87c6632c9d9592f29993938e38e5197f097318af28f89c53c54af916c63c3a4d94c79ce1b1370e2e4ae4e32bc4d1e633f0cc959e4aac78d2b1b99325964dc93e4c4ec3395b2a65394f28d9646bc596276331b8764d32de3499c5a65c59971562d61c798dc69e2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_24 : T1 0xe20f040a9130904aaf1188842 ∧ T1 0xa20f040a9130904aaf1188842 :=
  ⟨ck 19 0x1e3c33a4f2659c55966551b94cad8c71e3534cac60f2bca63e0b7191d9f299961d270e3ac6c9994dc5ce2b4a91c795cb9654cca6f298d9592b34939e32b64ca726933c5a59ca96e319c6a70d95a61b39e31b30e4dc96336372728e63394f8c6b272953c36371a71654fc85c32dc38b83f26a62cf8b3464dc5a94e5c99b90f0e72aa791cca8e726398c7c94e4f8c742e333385a6c953cbc566a71a63b869963874e5cf, ck 19 0x1b2ce2d1a4c7857ca761b1b3352b4a6e199ca656b0e8f8c72a1772897387f19362d8ad18db318e3e5197433a3938d6c791ac6378ad15d864d8e1a3f28f83d0d94e89b8b59565199d29bc918f8d1b86936c8e794cb2ce529b2a719cc67c319e2ad945f8a545bc5391bb2398adf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_25 : T1 0x35a29130904aaf1188842 ∧ T1 0x6805a29130904aaf1188842 :=
  ⟨ck 17 0xc6a3719c8f12ce616ce4dc4e938579315b0e62d93270df0cae37c658e59526d92cb1c8dc65338accf0d5e4b26c67198a57e32a4e5c34e5c92e3c686d876346c79c3f199962b2c69e1cc8de4e2c999e22bd43638ce46f2632f2a327393949a671b19f0b985f89d1b29b0bae0771994b927c33a4a3cf15934b965617626e4673296bf, ck 16 0x12ac5873947165e44f269e4a26f0de344e98cf25678ad2cb31939f13a30ed85ab8d591ca31bf199525e34c98b2e36370786ec56378c72a6e2c9c36f1639646cce61c6953c6a7278c9c4e7258ce3338cc85fc3538d2e1b9c59964f8c716cac3658ca73c393f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_26 : T1 0xd60805a29130904aaf1188842 ∧ T1 0x960805a29130904aaf1188842 :=
  ⟨ck 20 0xb32c7161a714ebc32bc39a34727878b8d8dca61c6e367268ce21d72c1dc63a4cce34ce571a66531b964a373c969e5327264672e32f1b87271c5ab28b1786b2e47946c7f2386d875515a78745aca8b1e3389ee26b1633ca647473934de49393c4e32e4bc9652e9153657c983cb8a7f259619e2ca878b1e37913a86dc2e65e26c3c358c6caf1873e45cc72a5c317f22e961d279389996cc9a398a7389cf8b270db2a9cf, ck 19 0xa74a3ac365b1a8bc517946ab970e8d18f4aac96b90f4a1e53c8b6477918f25c63c4e5792c728cd39719e54728b5ca6392b459f0b38ce332ac3f194e321af92ccab259c3933e35328f171965564c597a33f138d98cc738d946657931b1cc34c764ce54ab4956f0cb86e3633e3346ca6631c7c9992bc9961ccc59e592ca5cf2a5f934a236573c54ae352b297298ee166cc94f8b1b72653867c5994b315726a55597934a5b8595c39c6f0ba4e4c6c8e3e1c4f27258d4e3e31c70fe50c70dba2cae3372663272b8d0be3c96564e1b26729b93139591b5c9967f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_27 : T1 0xd5a95642f1188842 ∧ T1 0x95a95642f1188842 :=
  ⟨ck 17 0xb198ceca51d9654b2af2a971a1e4cf2652e2b1ce16cb29b86b16b8cc71b2f194d19d94e51f25938695c6b15639c633b24acab8cacbca3694d2be5159c87e1a7319c9994e711ae36f158b271c8de4b1c99631bf, ck 18 0x50ec7198cacf148f9ca37158762736354c726c863d98e347c68671f16965a56331df1a6986ac9ca3c6ac62e31e649f9527331ac646e31ae1d72271ae0f3393e1ca4cb961bca8d1b29e5339272b19e29fc961d1b1c987c9395e4c71a307f0ce65465f8d46cb2572a33e34b28f2a395394f24b956724c7c8c7257939f1aaa4e4a7391c72e4ab27265b94b3265c6370b925e3d19915b872e1a957298cf29f864f51332f1ca49b85d9c69873e498a66f168c3b1e2a5c8fc68ce56c64df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_28 : T1 0xd5895642f1188842 ∧ T1 0x1a915895642f1188842 :=
  ⟨ck 20 0x1599399951d954a5a3e1acc6c538e51f253e4b1cb297256f0d1ca6593c66d872729a8f298d7932e34a695c3566561cb8731f247179c9339544f9e5296593395333c8e93724db26f0e64ce47933327158a6cb26e64f9447b2a53ca8d4b2b98c761d197c9946e53e4d31a4e2d873c361b8731f2918d3c5e34cfca59459c9a47e27172b05e4f0e3313e529c9f03b4e2aa9726595f91c9c69178e3518bc62b9655ca7c8d2ce5495c1bf1946c8e3f928cf2638d38f1592c68f3ca31e4ca72f8a9cb2670aec9a1cb9c38e598cafc58b8cce529716653c8e95729645b1f92c3878f294cbb86cc68e38d65ca65a6a53ca8e9394c6659731b929d1f8737, ck 18 0x4d498ce87c1e8b3619e249ee3919e3529792394f165a72a71a6f29878cc9b62c39ce1cc4f23782dcc999c8ce33ca38ace631ce533532f8563c9a52bc598cb65970d94cab27e4a5c5a58d2f199e4c6c8d9c671f1a3932e4e4693b258ad37916c86e56c6723d92ab06c9e193de12ec4e5372333953e4d459c9954ca7b23c647593c6a564c68dc7931b2f23397c6523b1957296393793272e3391c58c69c78f26562cf83cc6c2c9e32ec659a64d78730e1f23705792e5c47f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_29 : T1 0x34e2915895642f1188842 ∧ T1 0x6984e2915895642f1188842 :=
  ⟨ck 20 0x71a3ca8e59c596526c98f1658b5caf258c5e9198d7939559292ec38c9e3e29c8dc6593594672b2a658d65e19c9993e33931be4ca9c2ee52a1e3329bc991b2e2b3c4e33c39f0ce94b297393194eca6c33878cca5ccbe319625b1f8b38c8e4cf1f251962dc4b2e58b4ee2965c2aee392c0fc8cc972e50eef, ck 19 0xc95ca938ab2ca8fc62d70da1d946b18da3386f8ab29665c65f26964369ca78c3b8b48d72592d93394de2945e63c66a3964b2e954d46f24d935394e0df22ae38731be4d1c722ce72558d1d8c9e4f258e8cd947b916aa86d7168e65ca383cce48ff1a958c7631b394b19643b8f199962d83cf24b9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_30 : T1 0x4984e2915895642f1188842 ∧ T1 0x1b1ddaa4642f1188842 :=
  ⟨ck 18 0x318dc392e54af0789f19565518f2b23653b931b156f13938a55874f863a1d2729c6599f12b94cae2e1b346f1961e1c6c59f85cca9ca69a594c79319e469ce54acad3c8c79651b7c654b338c565b0c9e327ca346c78bc26e3719a63792657195a72b8625b896e34d3c998cb1657c8ac7393f11e1d19c9361dc66c5362de26ccc98cdc2b9a362be0e51d8d3718b6999ca952d1ae4b4e62a3372b266f1a98cae389ccae4669cc665e52c61cbd299f1586e1b39499e4f9334664dc69a53a6718b5394cdf, ck 19 0x26715c3cca64e3725c963658789ae32cf1a1b930e9cf11e4cd19b524b9961f194b1b933c792a731e246f29a2c3bc2ad38d8de2963398dc6971995c62cc9e4fc4792794999c9f03ea34d8cc659727c52cce58a9ce52a718b3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_31 : T1 0x131ddaa4642f1188842 ∧ T1 0x363b99daa4642f1188842 :=
  ⟨ck 20 0x129369c7199619e46d25c6f28e98d07b14e7319a4f22bb8c5b0f06d8d570e594f22c9e1cf187633e4cc99ca365c91e2e4dc6614e6792b38cb2c4fc5874e38cccb5ca8e531c6c761be4c95c52d995c998cca7631cbc952b91cb8cb2b32e4f0da533e2ac731c92b8d672363970da38b36c567c664c6b8cd925b2a79194f29667931c59738d19c6361b72534ce58f9499931e65333c65538f229a7915778c39c9c8b98f2b29e2d285ce714e3c69638fc8d3a62d1ae1b32578c1e653c8e531f15664ce5233e49cb2e4ca7f, ck 15 0x994e53c51e531b955173c8cb692e5532dc2e26e46b1b923c723997c1ace59331e5499e5470d98df18e592c6c9569e49ca5a636e333499e4ad2c718cdc59c968f27c66531a78c3ca793994b63338ab1685dc3a9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_32 : T1 0x263b99daa4642f1188842 ∧ T1 0x6c57c399daa4642f1188842 :=
  ⟨ck 22 0x131a33a3c637285b9933953919c5531e65c668bc8b32f0d8cd38e2d8a5f8ca2cf2a91d8e7197191b394c3aca59786ce332772a1b8ad459e4c70e78cc9e1ca778d49b465c8cdc994e2f16393c362738cd873786748c9e5ca695719ca64b17926d3992de44e6726b2b1334e58cf166726a4ad951bc4d92cb2e3385a6cd8999d2bf0ce38c652f262f26565e5332878d970d98c9f949c33c8e37c18e5ca8be34cb2a8acf0da2dce529564d87ca3e528f0cd953b8ccd29ca6332ec9b2992db268cbf, ck 16 0x72ca19f298b4a9f28b6c38d98cac995e4b38b4e4cd19a4fc649c4f892cf2ba1a3c8e722de1c63c3d13af186c65e17323661dc3e331598d4b3c36395c337c38d4ccb8c9cd8ccca9cc6ca8e3e4a17cd25c3b0df13a581f3989c6c8f2a6652b1e1c9ca7c9a6e4b46c9c98de27270d9a63c393c8ce53e2b2a58d3667293c1e8d5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_33 : T1 0xd98c57c399daa4642f1188842 ∧ T1 0x388ae998c57c399daa4642f1188842 :=
  ⟨ck 16 0xd0adc672669c3938cac6ce32b0e7198d725e25b0f2386f19f263938d2b92d9546a8bc6b92f28e52e4e61c663c69c9e468e3c9e54c3c55cb193dc8e358a9c9b29e4d18e61dc378d4c67187cf18b8e35328d9e319a33857e1c92e3cb9469c59963d833b4a9a723b92c5a8f2558c3b7c66524f169c36b1783c72e4b1cccf, ck 15 0x53329c5658e724d963c9394f261e46e4cc78cce52c966dc66631c78cce4d8772999932e5478cf0cd5a3588e77⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_34 : T1 0x72488ae998c57c399daa4642f1188842 ∧ T1 0x52488ae998c57c399daa4642f1188842 :=
  ⟨ck 17 0x4674666279ca3948f2b0ee4cf158e3326c78d1e1b619c6770b6636364c9f15a59539319e532731bca364ce54ae348f2978b466c9c8d9e4c3a62dcaa72a3e5528ddc4d936332c6b29b1633399c593b8d18dd0ec2e594f92d63495d19f2991b363372a652e5538d1b9472396339531be4cca572aca32cf94a7271a972a2e362be2d0e936cf, ck 17 0x1529b4696386e51b2cf1a8c3ac9b654b2bc1e1cc7932c7c3a372a3593949a88fe54d8cb341e1adb1b93172791c993c6a37149e4f28ab6389c56f23bc58c7a2b1e187cad90f83a3cac5e4746c86d9b25993e532c98d92b2b2b8cf2959591e7c698e386cc79349b1764acb1ac5658cf9342cd62e49cf0e49e3e2d19c56392e1bca1e64b2cbc9e48dcb285785dcf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_35 : T1 0x3632e998c57c399daa4642f1188842 ∧ T1 0x2632e998c57c399daa4642f1188842 :=
  ⟨ck 20 0xc6d2658d65878ce46f25398d9532cf079582b671c6e471971d9c666564b23b8c70ef1389c6e931cd3c88f2b8d564c68f83b171aab91cac5ca6c58f71a63958e4ab8d46ae3331ac7c3663949e2876c3e1d1e55298f0dc8da1de3316e51a998bc2ce4b7258f0b978d247e51d1c637179543654bc6953931f0e54c7f, ck 17 0x346c7199332f0b595951ca7c994cacb2794b332e53c68e33859d64ae53c4e58cce474a718f2c369e36530b72570e8f8c59dc6278d8d4c6e34a6c9c36e2a9c3c9b19c64e693e544f06cb8f06e333e32c6d16c6839978e313c7ca38e61c9e932b23b722e1b39e4c96c654bc8ce53e4d18f262b2572e53c8b658cc9c99f26392b8ccab3c2e8b386bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_36 : T1 0x6fe7c399daa4642f1188842 ∧ T1 0x1c156cfe7c399daa4642f1188842 :=
  ⟨ck 17 0x4c8b993b0e1f2a358ca38fc32e4d3271a719e63331ac698cb931bc5e34c7265c721ecf03d3879191e378b46c87f2a4ac7897874636cf149d26e2738b0e372697198c5a4b727c26d87e3263c72a3b29a63356545e2dca666472e2c7e4a31d97078c798ccf1a7c99195e4790e5651d8f26938a7634b1bc6698f86d268db19c9b1919e29e63467c699539391796197c672a2d0eb86c5b2679378ccc3c59c6339a371b28ee51b3271c98e29d394df, ck 18 0x1d1b1ac9c8726e8ad8ccf19992b31a9c69e4671bc6949d0ef1987316e473325e1d19cab94559a71aa2dc63992cb654c5f138d4b9c4ce665e555309ea5673c64a726d19b8d2b1a66718da7932a78c693c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_37 : T1 0x3884156cfe7c399daa4642f1188842 ∧ T1 0x2884156cfe7c399daa4642f1188842 :=
  ⟨ck 17 0x41e46f18d86c3e51d91b16c7465a78713a639718e64b39c99f2a64ab2c67995530e362f0f0e49d2f83cc62bbc6a65951665c393746399b946cc6d2e1c3dc1e5869e4c6a71638af14f93458e58fc586e49ce549c9ca99f, ck 21 0x15272b2391e2d61b8b4b187e34c698d725ac69b2637c83e64ab86b2c5d94c74ac67c31e8b62cc36e52b1a94e37394b2b1a7718c6ca70e5e350f1e348c6ec8daf06cc63c659718f0b958cb286db724d399265c59a35cb8cc33ab264f38731ca72e2c396c9a5f933319999899e2b297199f2561f1970c7a2971cf85a71663394ab2f199595873952ca53cbc936a59863dc38761f8726a339538b2af26962cc6e47631b1c7c51789e352cf0e854f6346b332e5c664cc6e471ca2f92758c71be34b2c933a31791f2954c794ad2ca5c99e346971bca4c7943a73859e4ce1b5ca98764df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_38 : T1 0x1ac16cfe7c399daa4642f1188842 ∧ T1 0x35c2c16cfe7c399daa4642f1188842 :=
  ⟨ck 17 0x2c68f138d31679338716970e8fc558ce647928dce2c3b634b19cc97ca658a7655c68e4d932a730f8b4cc68e731c66a5657c2ce172e4c6c719c999c394e58e387372a72365634f91b19786c6ca597c3629c5678c5a718e4d8f94d0f0e98b1f2a78994f2533ca68e2a3e32d0ef298b58ccb1e4c79f, ck 16 0x17321b3878f0e529e7198dc68e4b8ae3651c65cb27c9999632cc6b22d38b392be31c65bca58b7234e54b89c998f8d2764723b28b9b191f293f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_39 : T1 0x25c2c16cfe7c399daa4642f1188842 ∧ T1 0x35a9f560a4642f1188842 :=
  ⟨ck 18 0x123caa55a573293525b96543b1e4d40fb1a5a34f86cccc39dc9a531ca5b1a46f18f264cb467c366631ccb8c9c8cf31f28cc6f8e50dcb1aa89d1bf11c6e3656531987c2bc536364f25a352de4a393943f1ca63c3b945cac68c6e392d0be46cb70e8d6553ca53c8a9d1a78acd939378cc96594cf2315e52c93d8b5c58ae347954af0e662cc5b3e528f2699728716e2cce5654c359f11e468ee3c36a8738b3931b7c966332b9437191cab95c9978d34565c6b18dcaab8ccc65e3323b19cab199393646ec564738d874f296538cb9338dca92b2bf, ck 14 0x170f1c9598752b953ca8cb19c99e3529b9322fc6392ca9f2a1cae4cace334713b17ca275198f8b89d32a66392cf0de4aac8adb26395f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_40 : T1 0x6f45a9f560a4642f1188842 ∧ T1 0xe08f45a9f560a4642f1188842 :=
  ⟨ck 16 0xc9b258ce571668da349c71a72dca58d16e3c4b2e385731b98ab2b94ac9c70f8dca528ee49d478bc86731a1f8ca9c5ce57, ck 16 0x46716ca533953caa1b1b8d31ec391c99b86c6693f0e391aa78d1a747931e17265672667c19ce6a276321bf191e2c792c95e4635645b725665c65e07c93c95d92d1f2949e364b19cc69c6a5697925cb0df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_41 : T1 0x1c5208f45a9f560a4642f1188842 ∧ T1 0x145208f45a9f560a4642f1188842 :=
  ⟨ck 17 0x4670dc9664f0ca7279c5933b19947929b18fc4ce4e1cb64acc6e522af2636c97945338db193395332bc6a5e4939d1c70787f2654a6e2cd85b2b199c79494e4cb873c9b2e2cb2968ec9662f64cc67ca1ae8b4e25dc86e1b38678b2b94b29c9963cab1a54b38b9372a728b39e554acc6659538dca9a1e33729967945c571ac2e2d8f15c9a387e4707cc2f2c6f, ck 18 0x11d49c63705e6565a4738d23c1ef076653ca46ce16572f2639951c6c8f22d8f290f2e67191c6e933c992572b8c7e1a6caca549f0e63637934a658dc6a9ca67c5a4e519c8e68ade523671e499953ca659e543b287993c5a2f4868e5d166e54cbbc991cc6372b913e1ad15a37874968e5ca33657158d946b159f18d4c479e61e2d47c99f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_42 : T1 0x6cd5a1f560a4642f1188842 ∧ T1 0xe38cd5a1f560a4642f1188842 :=
  ⟨ck 13 0x553269364e4dca878cf28e5c664b4ce27391b164cee1b27c6638d6638ccccb15e31f, ck 15 0x48f2a58cf268ad85c7c69364b94ae332365f18ca6e4cb0e1f9324ef2935651ca3e532b169979138f2b2e4b3c398b3870c3e33c58e5e49d0b3c8de1c58df0b39306f38cce1e171a5c63e2ae32f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_43 : T1 0xa38cd5a1f560a4642f1188842 ∧ T1 0xdca6c5a1f560a4642f1188842 :=
  ⟨ck 18 0x54b1ca2db0e5325e23b9472a35f25634b3c398739623729c9a5794ca32ecab94363c79295cac5664f18739554bc69a5c66679268d2ac6f1a3654b86e33c4378c7a352cf0d8cb3364ccbf2946c96e4a78e436726c678c5b2cad8ad4723c9e51965c3659c67c654c4f23e41f0db2c6338b346e4caca87c9f86716e315cc8ec71a6e3236d2a9964e537271932cb97233594d39537c0bce2c7194dc7960e4e8d7131b4aae345bc6996536785c93971c6b86d1c9c6652dc3479479953723f, ck 14 0xd0ec6c398ce171f079592c665c578cbc64ccd8e32cb1a5e53198f8719cf263659634397ca2b6394cd85c6b25af⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_44 : T1 0x1c11ca6c5a1f560a4642f1188842 ∧ T1 0x38a411ca6c5a1f560a4642f1188842 :=
  ⟨ck 17 0x119c9399538cb3c6a35a1dc668b1e1cf2594679466f187662b32e19b1b0c7652be5333551a726f12c672c72c4e4da7832ec9cc4d2ec67c60f19ca747908fe54dca46e0f13e2d877, ck 18 0x135324e561c96672a9f0d8d329f10f2e2764e27c8da5ca4d32637a1671738dca5364c6a6ce51e1cc6c55d2f1aa63389b33955918f58c6ce51e1e2ccbc95a338cc793527159b28de4ac9e4c9c7899c4f28fc65478b32e326c395c53b0e4e3e52e52723719671f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_45 : T1 0x28a411ca6c5a1f560a4642f1188842 ∧ T1 0xd386c5a1f560a4642f1188842 :=
  ⟨ck 18 0x2c697319c9a698d32e16964f19f0c3e23e342dbca4c67991b89d319dc6a4a76236ce34f162d589b32e30ece474c365789c6cbca68d4d655953955463e5645b298ad9c56bc64ea31cb1b2665794cb1b8d932b2e5525662b2dc550e76c4d93e1d4694e17138f8f26965964a6bc9c2cab61e38cf1365f25a998d274e29963c668f178743a2e5c79172ca738a9cb25b199538cf19c62d658cdc5679513c6918de47c587c43ba86672e331dc9f, ck 18 0xb46971a63ca61d16e653ca4b85cf0e8c9c6e4c793946b8cc6ca62db933252f2991db8ccb23725761ab1b256370c768b5f2639478c6743594cf27932d94c9b1978398ce72651db1995f0e968d2658f1c9e170d9f0d98b38b1a4e1bc43c738e35e1d5433b29969c9a2b48e97955b94b0ec2e338fc594b1c64ee45b9468dd16f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_46 : T1 0x34c991386c5a1f560a4642f1188842 ∧ T1 0x6904c991386c5a1f560a4642f1188842 :=
  ⟨ck 17 0x1133c5b07c46a70de92a37232fcc1ce1ac73385c372aa7c3469e52b6529c98770e7c69a352f28d565338798f, ck 15 0x70db14ec6938f0ec9919c6793b2a51e471b1963e961c8fc96872ce46e3c552cb8d1599853cbc9966597878728e716b19f0c98f329e1b2a579463c4b9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_47 : T1 0xd24904c991386c5a1f560a4642f1188842 ∧ T1 0x924904c991386c5a1f560a4642f1188842 :=
  ⟨ck 19 0xb2b26570d8e3c9658d94ce4b1e1bc3a8e52d8e3329e1b32ca35a3ca1ce572592cc723f91cb1a6c693938db1a9978cb1b1694d95ca35e54c879c4e1bc8e6c4e5e4d1cac6363729f298d52e4d62e552d1e32c5671b18f9199c6b264cf9526ca970c9be32aca9f28e58d38b1cb8ac99ca8e5b266565e334b19b18b1e33a5e166c3a5c65f, ck 20 0x173233972a394b29d92cb47c693a33257c9992d2f23873938d67261c6e38727391c70bb1c8e591be1ca6cc698b9722e1cf8cc38e31e3c64d72b265a2e6334b79498f26518f3c5a9499c9a969e474e4dc6a4e5578b29ab26656552f236593c9c9992778c9b0d6476c94e6533c34e5595f26364b64b1d8b25c4bc6397838f162db1a8f9317298e1e5f1592ad195331e4e4cf95496658b2d9ca9e4d30ae1ce2c6d92786f198d6595c6658763273259d8764de55316ab166570ec94719e1e34c9ca7c6631ce4e4e33c658cd86d6539f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_48 : T1 0x366191386c5a1f560a4642f1188842 ∧ T1 0x266191386c5a1f560a4642f1188842 :=
  ⟨ck 18 0x2b3194e2671bc62ae1d994c78c7561b267921f44bca8ae259cb8b453bc6a330ee51d29cf946ca66ca6c4ae8f2364ce35c5a5a339338adca8b48eb26e633f0678e2d3931c709e4f911f187c1ab94731b390cdf952cb193c8e44e73c6987391b64e34b32cb316c7e44b6718b873972b2348dad9273931e46f29965a358b793470c73993ca85e1cdc393946f1634df, ck 17 0x5726cc959c361b58e0ec9e2727871c3c78c92b39745398e5f195923e533272a79383e4732724dc9a86e35b1b8d0db29b91c5c57271a66459f2718e1e378c65c9a4cd94c9c67c66938d725c3683b38df18d6334c2f159c4cf8594bcc5a653c3991c7c91e269d8a9cf2352e4cae5267e4cc626e46f232b9364af28379c58b8f0e4e4d873791ad2a61d1cbc994e392f134e964957f1958743794e2997263e4ac99c721d98be329d26c9a52a7654d86771927879c661d393e1571a56c52ca69f0e8e2d951f186f1a56656336e4ad326372547caa5726f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_49 : T1 0x376a6160a4642f1188842 ∧ T1 0x6e676a6160a4642f1188842 :=
  ⟨ck 17 0x71c332bca9c2e27970ac788dd49e1623e715e4ac66ce13a8dc47858b97f166594ac8ce19d46ee51cc9c9b0d1a6e5b267836ca8c797c5a52d46ae19e354a95af0792645b3c68cf8ccc78cc94b1f251a79c3479398f388ce36358acbc6c1d8ba592a39cae5268fc3b8cd2744e31b8d8c7f, ck 17 0x4c73196c51e1b3c564770d952c1e635f2329e19d07c6992bc669950f963e534c6c58b64e5c3f1a51b643a1f21f293b1e1653ca4f287e238cec6659c9f0e2da2d18f0e8a75ca66791d2571671667918f226d2e62d1bc46cee3170c799721e6b262d98adf15922f198d72693c98b4f86c732a6996371a662b94739c587994c9f8cd25b2966729a3997932b0dc698dcb253664e473c5a3bc498f8a371972ca432f719e4cca5953372a6970e87a7392b33498a726dca1cb92c752af198d38b93c390f390f9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_50 : T1 0xde4e676a6160a4642f1188842 ∧ T1 0x382ad9e4e676a6160a4642f1188842 :=
  ⟨ck 19 0x74699a31ad9c565663670979338c5dc63478d39523e52c8e2dc565c695f294a972e30e73932718fc8738d62cd1719658de171c519d8bd0e1e532b23de4ccc3c2d98d97ca98b2e295b9a25cc658de531b1963d391b4b1a598e4b5f16589ae1c7a55269436cf2586f293c34e53b899b19ca64b2f2a71c3a34d1f266329e371a68d8d78751636c6989b3c33b239b1a33a391b8a7326cf9342c99e5718742bbf189b17929c7299c9a5b266e28eb0578c719f2651dc6362b8e0dc65965f8ca991f164d2f29a562d4f163878cdf, ck 13 0xe565c598af1a1b9721ae726a26d63368b30f48e3f1a4e4f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_51 : T1 0x282ad9e4e676a6160a4642f1188842 ∧ T1 0x12d9e4e676a6160a4642f1188842 :=
  ⟨ck 21 0xccc95c8da4d1e5257c5934e634a39178a3e6c64cb19e789c66b3387329c5c58fc598ca67299971b8d3326e50e999c8e4ce371b82e370e6c7163f28d8d1e4b86c7395326a58d47874b22dc669ca6f0da4d963948e7338e1b2b16cf0d8b46e62f1959e32cab131e655c6645b7291bc31778d513a30dc7c5866761d8d715a8acb951a6cec6a6719f0e365263e31a731acacac58cc767264e7869d1b0e5637238d97874b2cae4ca74a63b0e64ab64b2adca55ca35971af147a1739531a54b93ca58adc68f8d1972a339729a5e1c9c69c999e16c93c5875c4da538d8f136e45919ce5c3a2e72327874ec663f, ck 12 0xc98b8cd71394c9f18f0d332ae57249c72bb⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_52 : T1 0x69d5b26160a4642f1188842 ∧ T1 0xd589d5b26160a4642f1188842 :=
  ⟨ck 18 0x54d078f1a537138d98d85d90e70dbc965723518fa345ce4bc2d61cb133e1c9e364cc8d5c87c63e472d498b4aa5e54e4c9bc38bbc91e3398747163c8ad8e1d729d8d26ccb61c64d99c998b3c23c67e329c5c68bca70b8b87f1a39470b2db9594b3186ce1b66373158e3f, ck 17 0x2aca3278ae259727ca63994dc94e0e3b86ac71ca65c92ea6563c4ee4c64e4cf251fc98d0cd8de527871c1db916c946d9726916726be53498dca72a563339714e558ec6f14c9c6c2e53e34ac6652f943958b1953bc68cf0e364b0dbe31c63716f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_53 : T1 0x1ad1589d5b26160a4642f1188842 ∧ T1 0x12d1589d5b26160a4642f1188842 :=
  ⟨ck 18 0x1271a64dc663a5c98ad94d8ac5787469c369c6a59e51732b8a9b174a4e53786c63ac661f1b25f293647651631bca662d970e5e34c99ca5872e1f94acc388f3c2ce2e2bf03655c5b387286f1a2f2539e34c6e2c719a5cb8d2724ce58ccb7264d6363e4b4c5472c769c4e546ca6e4af874a5b25c6ca6953ca1d8ce1ec8cb18cfa31bf0e64b8b8b2c786a33c54b87713e0e4e54cbcb16598c5be4723c2d98e1f2f, ck 15 0x144e52e3195c9c6f0ae5961cf18ce64637926cca6c68d65c8cde4a55ca72995f264e38c9d26792c6c659715672964df0e598599ce0dc565972a29f8cc4cbf1691578c5c638b387172f94b266b2a3952738f28b8f92c9c5a1b8cb0d7c6336527390e72e43c8cbe52ab30d9be45721e711e5730b9934b28bbc9946e517f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_54 : T1 0xdda9e5b26160a4642f1188842 ∧ T1 0x1be1da9e5b26160a4642f1188842 :=
  ⟨ck 18 0xcc617608fd16a7d0e53954a5c77264cc792a5f2a5869d9512b56273e4d50dc5c69a95e530e729f0cb3258fa9469b1a3701df26671927f0b38c5b91978872f07b2a58ccc3f92acb23b2362e34f26c49c5b0bb8d4b2b632bf28b92a3ca4adb91e0b69c57196e319731634db23c63c67238d9338dc1d60dce32bf, ck 18 0x25a8ca56f2ac5a5876352d48ee1399b7164d38b16570df0e0b526b8d38ca5dc963395c8ee54751c965c58ce1c9bcaa3a36437f0e0d95cc978cb1c6c367c3651ce487b2996c9b29e5530e5b18d8f28e632bc9a53f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_55 : T1 0x13e1da9e5b26160a4642f1188842 ∧ T1 0x49e5b26160a4642f1188842 :=
  ⟨ck 20 0x123ca6a1dd0cc4f393647329e4c59a1b4e9ca64f18f63264d89db0a786b259b8e4c967316372fc8e2ccb8d183f14b8ace3f1a89d1ac9e54b94ac78e4998ce39689b5e170e8f0ce5e23c3950e3f29954b87e2539ccca1c7656346c6e4724f0e73186cbf193651c5a70ef2591d90db3390f499e54fc92e465d961a3c6ca4d9c398d5c591cccce6345b3c19d8adc6319c6ce354731be4c2d86dc61caca33c95b8acabe2963635b1aa52cd2a551e4f259e527c3c698e4b94e0e937caa1d49b8ac665d8a97272667f, ck 19 0x332c70d6926ccd947389ca98b32fc58b65929e16722e57954358d994cf2957c63659946ce4a6e4b4b392cc6e1c59cb9534a34f44e71e1b14f4a569e24f29672694770e3b8746715a64b64adb2474bf10db6498dc98f8b8a8d1e64cabc958b9c966c8ce67c1ea4ccb328f198b526c3a6793e5168d37863e06e71b8cb26653ac5a7268b95954dc9599389bc65a23d8d45f0e8e34b93953c63a58c9d8b17f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed1 : ClosedState 218 (red1, blue1) :=
(br 66 (br 94 (br 120 q1_0.1 (br 64 q1_0.2 (br 104 q1_1.1 (br 96 q1_1.2 (br 136 (br 40 q1_2.1 (br 48 q1_2.2 q1_3.1)) (br 48 q1_3.2 q1_4.1)))))) (br 100 q1_4.2 (br 118 q1_5.1 (br 82 (br 124 q1_5.2 (br 115 q1_6.1 q1_6.2)) (br 115 q1_7.1 (br 91 (br 130 q1_7.2 (br 124 q1_8.1 q1_8.2)) q1_9.1)))))) (br 68 (br 100 q1_9.2 (br 94 q1_10.1 (br 82 (br 136 q1_10.2 q1_11.1) q1_11.2))) (br 70 (br 78 q1_12.1 (br 92 (br 82 q1_12.2 q1_13.1) (br 102 q1_13.2 (br 82 (br 98 q1_14.1 q1_14.2) (br 98 q1_15.1 (br 74 q1_15.2 (br 122 q1_16.1 (br 114 q1_16.2 (br 138 q1_17.1 q1_17.2))))))))) (br 94 (br 74 (br 116 q1_18.1 (br 86 q1_18.2 (br 136 q1_19.1 q1_19.2))) (br 72 (br 82 q1_20.1 (br 98 q1_20.2 q1_21.1)) (br 76 (br 98 q1_21.2 (br 82 q1_22.1 q1_22.2)) (br 82 (br 64 q1_23.1 (br 120 q1_23.2 (br 136 q1_24.1 q1_24.2))) (br 90 q1_25.1 (br 64 q1_25.2 (br 88 q1_26.1 q1_26.2))))))) (br 100 (br 74 (br 86 q1_27.1 q1_27.2) (br 86 q1_28.1 (br 82 q1_28.2 (br 78 q1_29.1 (br 76 q1_29.2 q1_30.1))))) (br 82 (br 118 (br 99 q1_30.2 q1_31.1) (br 115 (br 99 q1_31.2 q1_32.1) (br 124 (br 98 q1_32.2 (br 102 q1_33.1 (br 93 (br 136 q1_33.2 (br 146 q1_34.1 q1_34.2)) (br 99 q1_35.1 q1_35.2)))) (br 127 q1_36.1 (br 91 (br 130 q1_36.2 (br 136 q1_37.1 q1_37.2)) (br 88 q1_38.1 (br 92 q1_38.2 q1_39.1))))))) (br 88 (br 62 (br 90 q1_39.2 (br 122 q1_40.1 (br 130 q1_40.2 (br 138 q1_41.1 q1_41.2)))) (br 90 (br 102 q1_42.1 (br 142 q1_42.2 q1_43.1)) (br 54 (br 114 q1_43.2 (br 130 q1_44.1 (br 138 q1_44.2 q1_45.1))) (br 78 q1_45.2 (br 50 (br 76 q1_46.1 (br 72 q1_46.2 (br 73 q1_47.1 q1_47.2))) (br 102 q1_48.1 q1_48.2)))))) (br 76 (br 118 q1_49.1 (br 115 q1_49.2 (br 121 q1_50.1 (br 91 (br 130 q1_50.2 q1_51.1) q1_51.2)))) (br 91 (br 78 q1_52.1 (br 86 q1_52.2 (br 90 q1_53.1 q1_53.2))) (br 79 (br 118 q1_54.1 (br 124 q1_54.2 q1_55.1)) q1_55.2))))))))))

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

private abbrev T0 (z : Nat) := C (follow 17 (red0, blue0) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_0 : T0 0xd6a9d40 ∧ T0 0x1ad96a9d40 :=
  ⟨ck 15 0x46cc56a8c7867159c3e26c64e5c9c33bc8e15e9cca58c764cc65c9f, ck 18 0xccc4d1bc7166955935c8d95568d94e46ca39c99c5587387794acd238d5965c46a79347caa558d8d379438d29973c95399f131b964a72ca9e345b163c64e3467c69c9994e7caa2b659591c6b0d9ca9b94ca61dc63c36c656e4d28e72748abc65633c38e78c731c99ca8e31b1f23c9996e46cb2c5a721d9672964ce52f16563c9a65f0cb3879319e0e2bcc8ce4b794ca9971873b866b7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_1 : T0 0x12d96a9d40 ∧ T0 0x1ac5909d40 :=
  ⟨ck 21 0x2c9c5319a4f9c46cb2b4b8e2dc669364b2dca2e3657298cce4b32e32d3946715ca5391e4f385cb1b26e532ca6657caa85c9c5e32c6e4c6c93e42d968d58d0eccc5e31b1a4fc6543e3331c794cbc92e4db26346bf25994e4ce31ce3638c72a96796562b45a7932c72634e4b719947c8e5e19cb2c713ca8e33c47597929c4ce527173c5a3657924f29c99391e47f196171c3a3693c65a378b25ac8e4d98d2b78c6791a5c3a9b14ce8e37234b94e287794f2c658c6cf2523538f07599d91d1c6a794df18978ce51b38c3b64c8ae3720de48fe35319388fc6e32b2c1b2b1c593c39893cfca878df, ck 15 0xb2c4a71ae3655c1ace94af2984e7394d1e47672634d2e4d2b1ca8f2728d657952719c6a4ce372a5a7c276a3336338dc391d6632f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_2 : T0 0x12c5909d40 ∧ T0 0x37cac1909d40 :=
  ⟨ck 20 0x18f14aace706eca91f0716ce528bc99f16a1b1785c9b8c8f26b92c594e3997266565c59e4b16729932ac6d8e4f163994a6795471adc94e52dc9932b87338cfca6658e3958b5926c70d93e48cf18d964cc6f29c785b2e3327331966952f263b2636e265c9c386c4dba4b2b4a3397b18d4af2a52d9534971ae2d1ab1ad951c6b952562bc56b2f8a65595a5caa3c789639c3f1998ac4e38cbc96276726e32c4b3c359729395e2a3c9719533e31c5647c8e30f8c9b92cf2f1964c2e33ce4c6e4ac663c6792b15b1ca5939c9a7445c785ba3ca6338d728ccd6e548e72ab28c5d94c3e2e1a71f16532b96919c6f25391b0ee5e54c58e44ee4cca733c9932b92f2f, ck 16 0x1ec399319b11f92760f2b8cb27c2e1b6371664e1cd31cf23946d83c3c9378cc9e2a8f1bc96329ca38e3cb83d18f253e529637192e4f2a91f8b1b158b63c8e3395e1cb44d9573199591df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_3 : T0 0x6bc7cac1909d40 ∧ T0 0xdccbc7cac1909d40 :=
  ⟨ck 12 0x33243cabca9878e50dc38fc4ce6962cf1873169719e48ed2f28d8e3a4ca1bf, ck 20 0x4718cf0f2588f51392f169791ac68e4769971a1ce972664cf91b3271e45b19633bc99551ab3865398df266539529c730af8ab630eac6b23f21726e4d946f2a29e2b331978d14f192e1cf0c6e9e4c8af7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_4 : T0 0x1bf9ccbc7cac1909d40 ∧ T0 0x3823f9ccbc7cac1909d40 :=
  ⟨ck 18 0x1c637272a9552b2378d95c63954ce536534dc68b64c6395394f28d87c56b92b522f078ce37ca36197237859b0ceca38d6593e531b8cd32358d329f225cb8ce346b8cb70cfca8d86d930ea55caa6c66a3c8ab9964fc634ac39b2a79293dca90be24e4eca378e31f, ck 21 0x3ca68f1a67258dc9938d9948d665c94ce3c5a33e1791c39caa3c63f1a5387386c9e50ba72719947728f949cb2a632a5fc317266b1a68e36372652de486b653c6a3c959b0d997934c3f193895d92b33389cc3e4e526d268b70d8cf139c59e277126e34b923ac36564d8f8d351558fc98c665b8b5899c6e4d2c652bd8d1c66caa58af193a52b2fc562e0f61c791d1a7156c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_5 : T0 0x6f2823f9ccbc7cac1909d40 ∧ T0 0x4f2823f9ccbc7cac1909d40 :=
  ⟨ck 20 0x1526c472ae8dc689cb0d6376274a8f5c9aa31ccab952b85c66c55c68d6723b2b1a9f15331395c86f8548f672b2678cac7386761a3738b4f182f61978cce1ad0c7ca5c671366b82f26c8f8d32b0e1f72aa4ad95166726b94731b295c78a639d0f946647e3330b9ccc36b8d2b259c6a5c65931bf19a32b8b272570d93794cc7266ca64e4d78656b255a5c63596792c6cb8c671f, ck 17 0x54572c4dc363c36992e4cd233c9a655f264e4d1972e4acb19e52cccb2cf0ce69549ca673869cc6a3b951ab199cdc2cad26378cb4a57360e7384e9ca64b67c39a459cac4793c99632f933158f0f8cb0c7c4b1e7ca5932ca561f871b2ab2a875e29b42f8c3cc3971364d3c7c6991ad869b931b91c8ecc7c98d64d38ccab339298f332ae4ac71a71b8d325ca663cca9c699671a6939539951c5acf265631ce70e4d94e587e2cd1748e33ae46c7272672a58dc9a94e594b8d2f1aa93f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_6 : T0 0x69b5e2c1909d40 ∧ T0 0xd449b5e2c1909d40 :=
  ⟨ck 17 0x5c8e4f234ab9a6526978ac72f2339274c6ab92d26879c3c78b45c58e1b728d98d7c2cb92e274ae170d70d4f1633e1b4c998d2e792cc36652e49d23bca64d38a72b2967932c718d9f292ba678d3467262f28766729cb8d2365562d32cbc64e5b1ae35264b8ce8d4b2f1a2bb119c5b393878cb4fc65954cc36c54f1953c6961e57871c663c36474bc38727e349d1c95651d99c4c5373af, ck 20 0x128f32999c699919cf2672394d9474e4cc6794c5ae54d1d235a34b2f29727ca960d8dc790ce5716998d935caa33b8d197198ce8d1cb8d3c62da54ccad9c95a792a61af09e726362ce49f94c595d255b271979551959c658f16c4e98b4b8d70d98ce5a37c8cb89d93934371b1e31b64c1e3c989ce365c58acbe52c64b9c394ce1f29964abe1b499c658d70e54fc996646794d91cb8b4d8b32ca4bc698b3a9cae33c876695271ce2d398ccb6330f0ee4a670dc59c8ce2b8ee19c6719339e51c6b1697264b95a1f194ee57⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_7 : T0 0x9449b5e2c1909d40 ∧ T0 0xdceb65e2c1909d40 :=
  ⟨ck 19 0x13295c6ca1cba526c6f2a389b328cf9874cc73c9a52978cccace53654ce514be4f0d90f93583b49cb2b81ce2d1ec4bf28b652ab3253e521e9c986d8d64a733c96338df2387643b1b19b6463873d2668b338d3c68cce16c785ccf29a62b70da91cbf206e3d8cd2b2e4666c8cb9c1ce63660dfca6562c68b70c6e9ca61d92e319b36728d98dc57913c62d9c939a370b61c9678cf94748f0d3a633c5639571a4ea70e624e2de9e54c67259ca8f0e785b0d386d9b14e479595645c3cbf, ck 21 0x1cc964d50e591fc6958e506d65d163e3943394b5e4aa59c6c66358acae5724e37138cccafc9965469987c6a758ca658dc66ca54f0d9c65e327253653c66c1e5871fc6936233e49ce5274721f8b2a631b71995f258b468dca36ca635c8e47e1b0ec6c56a94da3c3638d8e54f18e85d1ae343762f92d1b929d193a8b72a36b2565972a5718d61ef26392a71699c678b171e1c6c65932d972a8d9c7915b19a1c794dc998cb948dadc650db72365b8b1b3472562ce2b5655270ebc6a6587726932b36567238cb8d394b2c678ab62d78d4c5b14ae72a94cc6a4d2f3945cc9bc62e4d3163f1c696f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_8 : T0 0x34fbf9ceb65e2c1909d40 ∧ T0 0x24fbf9ceb65e2c1909d40 :=
  ⟨ck 17 0x529a6572c6955c6672a1e45dc61ae5391b518ee5c6a29d8d1f268d6b2a94e4cf0b4b656532f, ck 25 0x334672a659c36636333c98d8d38d671a66949e4c370dcc4d723978d3199ca59d261f198cb7899caa54d994773856c71a66c78d26cc7633469ccab23659c369c2d962d8d292ce6cc936b266719ae466372967295c59b946ccbc64b6389cdc54cb9a9316ce5358d35964d62d4a59b26ca9c6b18ee354d266716a726c56c9e549cac6c59bc65a4c8dcc79338ac9d38d4a6cfc98d636586d88ea2d9c4e3c3c8e97949ac8e2e2c7933c99b94b1a7165b1193db925c658d9349bc9538d70b39329c798cfc661cb0f0da3cae2d30e78c28fc9694d958ccf23378ca3a54f83c5b075973c4e6262ee94ac9b931cc6e4d263a5cae54339972b94c6c2f264da731993999f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_9 : T0 0x3883f9ceb65e2c1909d40 ∧ T0 0x6f2883f9ceb65e2c1909d40 :=
  ⟨ck 24 0x14c6a27a25f16591d8791ca71a93363c8dbc39958ce361d1e52c5794e32e8d52999370db198ae70e9c8b2cd93679534a2cb715b2b1b264ce32d964c6cb3c6932d8cb659585dc966551b58d19c362d398ce4ab65c2e678b345ac69c9e271373ca68d95951e538cf94732cc58e4b9c9a718b38e3c66c6353e2b4a9cc93b14ba7116e4acb2f19637c45365c5ccaa26b3e2c5738c7326746e43cb1a4bc5ca8f0e26d9f1a45ce527459567965332c6cb9662cc698ec3656972c8b1b38d1e35e4b2339caa2e9c78d33438b9c667262e654a965df, ck 22 0xc5a8f0aad2c76619dc58e239cb2bb18e658c6cb9352e8cf13399ca6956658b532a8ccb970d9c95662ce726653b92c1e3d1c664d6705d7951aa2d94f19b291f2a369e1b25393c63c699e4d3272338e555c68fc8b593915cae4b2565e19730cb8cf952b2b195939333e25c672c93478dc58ce4a797c58e9358cce51d2b8d15d3c52ce46c527c7436e39516793332366a3369524d8dc66c97c9695ca5a3659654d952f1a4cb7651cc5ca71b26626c73f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_10 : T0 0xe08f2883f9ceb65e2c1909d40 ∧ T0 0x1a9208f2883f9ceb65e2c1909d40 :=
  ⟨ck 21 0x3d2a8d4f2a3949e47236ca3f0ce3632b8c72396c5ae49c6965ce1ac7198e37c9531cda56193c9cd931b872e2ca9656cb25c6e4ad319c9aa594ec6c66712ea48dd394ce363794d2ccaa72c6c996334a3b1965e571696c9a59a331b86f196331b0de561f9332669c58e5c3652f19599658b1b93e4cac995c999655c2b39994d9472f296a9599965494db2e5272cce33957262e533997c93a5a391b1d85d38732657236670e4de34b472e1cccc9a8d71a787328d8f24cdc58e33ca6f, ck 20 0x364e1b8e2cce1b18f293b1f0d5a638e1c6cce1b45c3370b3656e17436c68d8cd9f2639a34e0eb3932acbc8754b8d94e37185b38746378a6715953965e3558b5c9a2cb328db8b331c5cc99e19c698cf954c636b2c6dc965393958b4b16726a5c6ae34b32653e34a563e29d327269f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_11 : T0 0x129208f2883f9ceb65e2c1909d40 ∧ T0 0x1ae548b65e2c1909d40 :=
  ⟨ck 17 0x1293634f0d4a723b8d31b0d9e4c6ccf2a991ce4b38d1b18de4c9c1ebca6552cae5298f1a718f9471b8cd0e730ef18d339531ca6d395199c68ec6b267856cc9c935c8dbc9272370e68d2bca96343b8bc6964b38b31be527386c9b0d59ca8e4f14b8d595370d99c5ca59519e31ef2338ae4b326e4732967225cab38d718f83b0d9ce165c8eca9caa65c9993479a3e26718aeca5586df, ck 15 0xcf1ab152763c58e34e4e1d1c3c6f18cb8b2e54728d70d8afca38d38b34ca63b2a4d8dc963789c56f1959647463d8c761749bc595293e51c9633c95b232e4b3e4a9971ca39f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_12 : T0 0x35a2e548b65e2c1909d40 ∧ T0 0x6ba5a2e548b65e2c1909d40 :=
  ⟨ck 16 0xd0f11f09b98f2670cce670e2d624dd2ac9cab2378ca71f1a1c79194f72a4ce53a1d436b634665ca5e5271b238e5f, ck 18 0x534b21e83ce61a71633b86c5637312e71790e63964b33c994cb972593ca66566e4d2347cc391ae6f192e4699b38732a4caf163b92a3792ab3327319f18d8ad2728d8ee334a9c6c92f238ae7156c558ae347e4c732399c64e370d59c8cf1a722e71b9349aa719395f18d634764965d392c7493b199c954b8f0b98dca4e95267e473350c6f2a363c58d8de31cb1a99953b2ae3325c5969538adc999a4ce4ce5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_13 : T0 0x4ba5a2e548b65e2c1909d40 ∧ T0 0x1a6148b65e2c1909d40 :=
  ⟨ck 20 0x273349531a3e4e4716b86f14b8e4762ae362571af18ce4f29938ccb94986f2a8f2b872f1a91b319b2e2cf2369874d94a99e46771a18f31b60f364f0c79948e6e1a5762a3e273271f2a8d4d8acce30ed926792cb46d265b1a9670d93558dc2d333934a96785b1b197ca714e32c6e349d89ca3f26656333945e33e4cc6ac96c9a33987338d8d4f2658b1e3545be1d0f1a371694ce2b38cb38c6ca8778e4cc8e7c5a5a4de52b3169c958cc5e3316e551b2c8ee32f162ce1b3f, ck 18 0xc671a2ce7166395c9b29b26364d631f219c39c69a63e32ac99c3358f8c731a931ef18e29cb89b2e4c69c567c398565339e2c48dd730e635961cd2cef294ac9e49e15d0d6e4671c64e35c6360eb2c9e2cbc4da1e46c9cf8c6371c96346d93e46c99c8ec8733c6c392d98b7c8d6893ca33c5b2a652b0dee1c39c99c9e44f2c8f1af⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_14 : T0 0x6b55526148b65e2c1909d40 ∧ T0 0xd40b55526148b65e2c1909d40 :=
  ⟨ck 18 0x4674a8f1a7296a5931e2acf25693b2996133e32599f28cc3cb2b8b633270f26658cbc6723e270ed92cccc5a996729a63599c35a4e4c9f27c6a94cb26713b25a5791c99e54297971b24bc358df1564e331e34b328e7951c9ca7c64caca59c8e4cbb1ae4ca71f, ck 15 0x34c998e595c96c4e6353c34ce28fc68c6c656593626df13aca6592e1c3e1cb2c7c3178b8cb0f0f0cf8cc7328e599c66338d8f8d1c59f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_15 : T0 0x1ae140b55526148b65e2c1909d40 ∧ T0 0x12e140b55526148b65e2c1909d40 :=
  ⟨ck 18 0x154acab269c9aca39439cbb126e23b8d4e32f29a65395931cce536516d949f09a1de346b81dcc54be32c363c46c79f268b32b8d2c94d78b3074e2d2e2b9e51d871671c6563e22f2364d95cc39f1a47664cb23d19e2c9c6e0f14f0d6597946395c6c5b8acc68d9c3635655c3a59635c69a786ccb5169586ec33a572aa5872ca379e4a8e726cb8b32637265497f29663994ab83733951a6cb38a372a70973b198eb14e64f8cca72ac6c64b952f258d712e5f, ck 17 0x331c64c78bca8d86ec3a92e278d6323c965723b83c9ca9c71967c629cce517ca8ce2cc8e719b9465d1998de1b1b85c546c298bbc38bc2df2e46c6c96c671634a9d95caaa3352b1a5c658f8b0bb6532a3c6967f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_16 : T0 0x69e5526148b65e2c1909d40 ∧ T0 0x49e5526148b65e2c1909d40 :=
  ⟨ck 19 0x528ac6e5264de5465995d1f0997a16c934ee513e4936c6f1a68e30f1786ce1c6cab94c65cc9a4e72a8b2fc8d1b2d29671a2dc6564ce3c98d979551b2372595633ce34a7227c690f93395c8e38fca61b28e4f0f28794f8c5e545d46d0733b0f2678d268bc563323e4d2b32f1994ca79873c8ce49e4ab871398ce1b3c633d9c5634ab874b1b8b6266728ec6e58c94ec6778d4ca731a5c6ab16a68f19951e54b392cb4a71acfc61b266e1e58732c4e58db266e531cc2d9991b38fc3464b633e0dc3e33436361e4dcb169c35b24d92746e3592958dd2a7ca94a33c553c91b6572678b8b2cc397ca50f1e51d2e7298ce3e259b29597264d92ce319a6ccbf, ck 15 0x3b14970fc8d92b27c476918f25b2aa67232e7872658f8cc2f16724ef07929719ca58b3723970e2f8b166cc9a8f29789c693965c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_17 : T0 0x1ae5228440 ∧ T0 0x3782e5228440 :=
  ⟨ck 14 0xdc852ec938f8d2a1bf263391d86986c7b3299869ee307cc86e72686b8ef, ck 10 0x47468ea4c99789d4670ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_18 : T0 0x70c782e5228440 ∧ T0 0x50c782e5228440 :=
  ⟨ck 13 0xcb15499579706ca78ac6e0db0764fc34af2a392d8738d1c5991b2f163363e1d462dc9c6639785993724ae0f97196947f, ck 19 0x343b2b28b4b9547465729b950f0e65f15946e1c3678b34b385bc2e2762adc6588f49a34da9c34764b367159995994a6f8a713a35652dc93959e54c6339538ccf1bc6346963c3662e4cbc2d9e46c3539595c62727279e0567c4db8c994e65726c6c63c8a9e93a339c61a1f0dc7259e332739519362f267c9364d871d875271bc64cad64b38d94c93727f1995107b877079c6a96536565e329c8e27319f2a3c8b2f85c4af0b5b950d95ccc8769662b363c330dc7863ce3e2b30cb648f958d18d927c1f933873c687433947c6791565c6e30f318f0d8b8d3f0d138f8670ec7932c6c667c5a464f197949cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_19 : T0 0x364a81228440 ∧ T0 0x6a464a81228440 :=
  ⟨ck 17 0x12cd0dc6ca87c692e1ce19765297237158f0ee51b2cb9469b19c9bc599325c8ad8de52ce4d32a8cf2e332ac956926f3198da3e34c98f2a8b8b3f254e9636326cccca539b8ac6c5a4f2e4724df24cc64e61716bc3e31c958e95c8bb2e465672f, ck 19 0x44f2cc8b94ca2e4b65338c3f0d93871cd87338d1e78ca3c633c38e31a7ca95661df21e3394e5652633c96786c3c91e62bc45b2e1e5e53c64e6546c8e46cab8d4f95498d711c5bc87e34ac39a3cbc658ad29c36643bc8aec68f83724e5c598cfc65834d987651f161d721c7c96c987395b931b93329b30e4b72f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_20 : T0 0xd30a464a81228440 ∧ T0 0x930a464a81228440 :=
  ⟨ck 14 0x1524e32ca58c9f313b91e3186df20d7878e4716ca96319bce1cac6728f1f2a629d951cae32cccf, ck 20 0x16c1e4d8f5163c6c51cc6b8c72f2a4cd8b47c8e68a9c6726e92b2e4e48d7478cb3c30e1dd91ac6c593947e4b2723e31c39c58cf19f1a2a653e1b18ee2c8dc723656533f299599336529cc9d92995b1e518f1a792e0f13b459f0d947499718e479ca6378b1b19ca52e661c7b0d664e3e1b2361e13c9c3b9e1c71a98f1b28ee32d31c72669362f0eb0d839cc6794c99ca536fca69317655331c8f952ca6c66472e32f2999794c70b964f185d99346c9f1a927952b271ab394cf23a3e34cb233947339c986ce32b26c59f1a4cc931af946b32366f949389f1a558ccf13a1b38b87329c3b95589b523bc638dc8c7a347e50b2bca9963293c68fca5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_21 : T0 0x360281228440 ∧ T0 0xd326060281228440 :=
  ⟨ck 23 0x18f11bc339637268ca7307e2c873e4b8c5d38b2ca2d527871f251d2cca934b9c930f99ca7c45764c7919369d15b8735e2c59973c58d1e558b1c69538e38ad47c9946e1c6f1678b19c8cb9635d06ec939588f3e50f0b5b954b2a98b6c69b1a31f2a331b8cb6531b719586de2ca9b238b855e4c9b895cac5bc4b91e438e372788ec7c586dc1e6531b92ce321dae53895b1c6557e263c3a571b2c8ee498dc6b0ace34794b266f0b278fc968d1e389c74a94cf852e93958b1cb29967c94f85c36cbc60f91963c5657962d21f0cec3f2391751a3781dd952279ca8f90f1565cb291d1e2f0b38da3193ce4cb72a38d55f, ck 10 0xcf25958b9591f0e1e34cb0e78d1b169c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_22 : T0 0x1a91326060281228440 ∧ T0 0x1291326060281228440 :=
  ⟨ck 18 0x6c9ca8ec6364c71f16365246fc9a64d8d8d46cf18c6e34a9371aca5678d3c92763278e4a3ca4e3e34592cf89b7196661d25e1ac9b8d4c79274a567163e2cc5ac69d28dc52d8cb8733970e92ce5533c64f8d13b13b932c5937199c661b9664ad94c6557ca9f2361cc866d955e2a8b4bd2589d8f873074b93b929b1b2c9ab3163c69597872b18b719c396f, ck 18 0x12943f0d4e32b22cf1b8a987c3ac4eca91b632e49f18ea6349b8730b9e1f254695a378d1cb9530e99ca59fca68c4f1b1aac9b94d18f4696678aa98e5c4e2b23e66363595e332a9c9ca970d338ce2c724e71abc5952b8b91e2cc738d4adc5878b65326c99fca6543a33e172e2364d949cbe1c9b0794797236985e3932732bf2a4d29e1b23a55c553634ce37261d39932e54cccf8ca53991f24cb8d934bc68d9c4b6e4cb1b0f26c5ca361cee348dcc2e96326f18cbca4c5b92ad935f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_23 : T0 0xda06060281228440 ∧ T0 0x1941a06060281228440 :=
  ⟨ck 20 0x1c618f8c6e1cb3c952b436356794b2b951c9acae546b8c3951c72f154c72e52cb8d4ac7c58bf0d94cac1d63c476545b38d8b789b2728dc45ef1958760778ccb4591e37194d9e4b15c786b31972593298de3952398de34b1f18c3e5f20f4792c6e48f19ca1e8ab3e2713c9669cc66652bc2759b22d989d63c5636656231b3cac92d96e4c9b2361f8a7272a39f8b2b5198e1f164b64aa6c6e58d52676c39a1ad3c9872e34e2ca633cac367e471b13a34cca66794e4a67f0c6366361f0e62dc39c6a51cab89cd26ca9a7932e332b0f162dcf94b1a55c64cf2b1a8e46d1f18ef, ck 20 0x15469c23e167465ec65b18716785f2538c70a79e1a8d8d5e349c7197c983cce5293b944b9cca2cf1a5c633a2e4e2e34aa72a74af2a51a69c5acf8c659ca689e3e319c3726495ce1caf26678cb1ac667330e9a4e4ce17c399633c92cce547339729bc2e651e295b483d874c7c69c5a78c6ca3c9b2a2cbc6358731f138db8d4c36c8e4f28e7ca959658c6ce649a5e3469ce323b3259938d790f27256781e4de30f328b2bc51e87b296359913d2bc9a2b2b0dbe51b19cc8e933259719f19931e477933166a5713c68acbe3531cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_24 : T0 0x378141a06060281228440 ∧ T0 0xe024078141a06060281228440 :=
  ⟨ck 17 0xd52587a51b9331f264e29c7c91e1b32a335cc8de2c9673c6a9923f1672a962cb1b8c98af18f85c9583d72b0eac6913b8d78671371a55c39989e71c865f932f2863c8ad995e19c59b8a71b2370e2e54f1718d951e4c78cf86b4aa23e572c38ade0d71655c2c6f0b93592b30f3f, ck 16 0x1b4ac272e2e1c71c7718e5952bc93a31178f1c3678d0af42be31635f1a38cd38b4b2a378a97c8d94e38a8d5c3b8659cb7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_25 : T0 0x1c82024078141a06060281228440 ∧ T0 0x1482024078141a06060281228440 :=
  ⟨ck 18 0x32a1c76ca6aa591ce4cce0f70d19789c670ee1f12b64e8b23e19b619d2f18a971e92723694f15a87722f8d138f90ce370f0e3c8d58764f18b1ce533e08ef2c65c97c992cce2d29c723e34ab2ce43aca9c69636e343c68e58d8c6cf1873393655f26874e15b3159d25b85c8e1bc65a394f952998c78f24d94b867392f23c35f, ck 21 0x32670b5871723f29c94ce29cf186cb8ccca55662a72bcac63e1ad199e55c6394acac366571e47159ce4cb2ac95ce34cac6c7c19cce2e542de34a6e29d8c5b0f11f1a6634e631f8c638b1b3b28bcbc644dc1e3c338ade0f2a46f8cc672b0fca638e533195ce46c729971564cf1e1b4e45ce1954b9c68ace4c5cb92e4cf166365386cae1b3c91e63f0cb683d8ce498f0e38d668ab27c4e65e4562b8c7867724e2b72463c95b978cca33c5a8f29871ec68d19ce2f19478f10fa3394d63239b2c1b939f87497191c8e719e4cab19c66393e5c38762c7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_26 : T0 0x44078141a06060281228440 ∧ T0 0x352ae5108440 :=
  ⟨ck 16 0x2d0f4571a6386f1a5273931b2d85ab07e0f192ce6537c83c9c6637931787932c6338f95725393938a3cae32c3a72a723695e531b326a571995c9c667c39634ce9163c9cb8c731c3a972992e53a4c672bf238c3ae1d83c6d8c6cb25e2b16659c5c95e28f0f1f, ck 15 0x32b0e567287a31e139c4e532f94a741ec3938b30cecf14e63f18cf16a1670ec393f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_27 : T0 0x252ae5108440 ∧ T0 0x6915e2e5108440 :=
  ⟨ck 19 0x65b2958cd8e363239ce519f2658729f29963638c8dc717951b0b94b6385dca59712738de2c6cd462726785b8d971319c996e52e5783934f0f3c1d6a46b31a9e4c72a33b39951b2993c1e671a395643cb94cb6273728c56e2c3e3473e14e65c59718b9c6368cfc8e8b59548c7c3c61ce792698f1a32e2b64caf1b138e49c723b1a7c632ace30e5d0e7c68c6e78368b8f26585b6353c665f216cb98b19c3caa3235de32631665c5cf1a2caf1e34c6962d94f94a43d738b0e53c34e67c96386e33472c7946b2a570ad8b62e1b38cccb236f16632e3391cd2795e18b2b9572871ee4cc8ed10db639c958cb44bae48d6c8d95f13a9f, ck 17 0x4cc72599533c61ce372a4e4b85e5c9664ec7264b1e5725994b179871cb2f198e28f2c9339791b32a9ca9652cb38b2f898c6da5349ae4f299539533993c59a4d19d978cac6a17c994e729a61a71b8ce1df169363652cca93a2ce55633f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_28 : T0 0xda0915e2e5108440 ∧ T0 0x1b01a0915e2e5108440 :=
  ⟨ck 14 0x10ec9ac5993c365174ae358c61b47c3f14e8b187dc4e1ca5786cb0bf, ck 14 0x24c9c5787c661d8c7943f196334b94ca3e49c57546c7c661ca979519e54a3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_29 : T0 0x380301a0915e2e5108440 ∧ T0 0x71080301a0915e2e5108440 :=
  ⟨ck 18 0x2ca63c076d8f2ca6478bc598d98d0dcc6bc3993869c79485f94cca52f3c9389ca670ee499c4ec9958b78cb2a35c650f2be2b2ca7c98b5934c972564be4d343b238f22e53f, ck 19 0x31ac6591b1b8b3c9b078ccd95319e32b8e46a7948f1939a2dca5a56655c999646c9fca31ba6949caa63cc63394e327c59765561c66c69957c19e5531b90e372789e46c9ca3ac3c694b9c9572269cdc35ae1cc70dc68e38d393c963326e34a8f8f8c714ec4e37263ca6f264ae46ca9e331667278746c3e549a3d1e3394c365d1ab0e72e35323a70ba323f24acae1b26c71bc9587877078c99c5ee1b1a4c77078fc3936474696c9e524f1b1978cd86caa58d3c38e64cb9327f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_30 : T0 0x51080301a0915e2e5108440 ∧ T0 0xd82c85e2e5108440 :=
  ⟨ck 17 0xb2b23c992b6572caa38764f28d89e0778ccc8f28bb90f92c93e523678734b294f25949dc646e9c6530ee46d8d3c4b94b992c339e1cbca54d994e564d25e4be4b327318f196529b38c973387867c964ce59a1dc1e946749cab946e1b271b19f0ce538d5f, ck 18 0x14d231cce34676ca62ae3631b38c7c61e31cd9324de46cd6267c38e37238739330e65729916dc72a5e326e4c39bc395658cb32671338cfa4718e6372679329c9a5c8ab8d8e2cfc63350db193e33165c8e978a9c98d8f16ce33711e554ca5c791cc58c6f32837f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_31 : T0 0x982c85e2e5108440 ∧ T0 0x1ad548c85e2e5108440 :=
  ⟨ck 17 0x438cb94794f19326378cc6b319cc67c86726c67943f16383e49c6cd1b8691e4b8bcb1947791d2a4b728cace2cb91cb27cc563266794d829f0e2bc67f24e1b64b386b1e532c6578393c569c65c9a586c7258ee532be166c6c69995c478a79f2394cc5c6e54b891e63e199d266c86d85b71bc68a7391c58f92b8cc961cb85e2b2f1b13a467ca5e4cc9c62b4ce497646cc67c58b90d9f15932c69b8c7f, ck 13 0xbb48c7c61e382f233e1ccb3c662c6f18a872c7ce3c965269e499b90f16726f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_32 : T0 0x35d2d548c85e2e5108440 ∧ T0 0x25d2d548c85e2e5108440 :=
  ⟨ck 16 0xd03cc71c5a89de0ec8f158f0b51ba2fc96931785c71b39472789727293ca9f0e9874787929cac598e53c395933e496b24d633715a4c7c3ae4b137931bc8e564e46972e2ccc65ca728e4ce53c8b86e31f1a6539e1cac1b6572e4726c37928e734946e72c3a3cf, ck 20 0x471ca66c56371399345f116c63c5e0f8ca3c7919ce4a7467171c99e319c7ca99173258f94721c7e531d29672936f1664b2ce13e55c698d94564f438e3e4c8ec9656ca7264999e2cab971a8c6d8d3a345caca593d1a719f193836cdb15912f9390ec6fc66319c8f91c664e593c8e4e5c3658e4c56f23567195946a5fca32d8e4b16572b8672a51b86c8df1c3a8c6c379531c5c61fe1a53c6632e6463cbc58d867255f18cae2c62bd8d2f863cb3318e391ec69874e2b5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_33 : T0 0x1ad948c85e2e5108440 ∧ T0 0x6b5552d948c85e2e5108440 :=
  ⟨ck 19 0x1546ca56a5c993643b954b239cae52b2c4e6551ae378c9b236c56a61f2a38b9392599f874a36645cf0cb62cac9b68567649c73c646c6fc6a534939c67950f16378b1993873c6b236e52caf22c59c6786c9b0ce4ce706c786cf87532395a4d8d5c5398db90dc85f3839b2cc8d6b1996637268e1e3f258c6c7163b26e542cf2366c4d6c8e4e4b8b4d2cf85d170bb1719979544e27998d919d14af954b17e15c3b0e8d1b370e2f256c9596593235c719f24e58b3a32f217f0787930cf25b24e8cc7325e3e38ca715a9c89ce1c7e34a991b87c938b363c666795532362f18e61b670e58f28d8d8ce632e32bb26362b27f, ck 14 0x4d1a8d263723e31f18d1e61e4cb1b44eca8f645d1b23955c992e72f1629b198de1d4b1e4670dcbc98c3b28ce7952f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_34 : T0 0xd88b5552d948c85e2e5108440 ∧ T0 0x988b5552d948c85e2e5108440 :=
  ⟨ck 16 0xd4712c565e26738715cb88ec6c7c65a9163e0d9cb0fc33662b1565f158c4f94cc3e342b9cc4e5394fc691b8ccb27951b291de324f2a7386563c9f, ck 19 0x2f1a62dcac6946e1aa47dca89b2e3339338d3139c56c5598b0e7c6617b8b1c8e2bc63279397c8acab62b3939391caa3e1ca3727298f438cce64b2b31a67e54721cb949e4d7893d193c337932339c95390f5c3f093d25653e8cc5b23a3b298e788f46b18a6e19c3cabc9669467336532c6ca71ad8b47c58e631b6472794cb66531a39a5c99e262e71b1a78cb29f8b26a359c8d1e3c661d927794c38cb92b8f1992c716e51c9ce549a9f05e435e3391ac6cf1a31b6364d6559719961b66e4c732a8b594972d268d659c6f16631d7161b62b2e5c61e3a4758e2d4cc3cf2635a43cce54bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_35 : T0 0x2552d948c85e2e5108440 ∧ T0 0x6bd5ca41108440 :=
  ⟨ck 19 0x18dc1c738d94f1c3c58a71e5236dc36364732b8e5c166cc3396ca3a2f09db0cee199c38f8d270e3670e3475e28db168dc32b9715f2338e64a7432f1a8de2cb34a3c9c65c6b8cd278b1d1b29396373847395c96721ec1ba6364f84f164dc58d329e3c9a319f8cc8f30707f32968d187e0f19727872c7f22ae2e19e4725670cb2743ee27232b98d95c63456513e4adc7950d9e5e18e3c71971a63f, ck 17 0x43b2b2664b97199c9387871b29e473c58e9356594aa4bc3931b87338d2b7278c68cf3193f19a31b16794d1c995c953e131e672637158ccf9296ca70e393663ca8fc992ae2b46792b85b2a9949f2a33c9167952bc6b1939934c96b95631f948f2ca591b794b193c66646ca738678b3728ce38cbc631e473933c94e46c673293e34ace4cfc659478ccb26e318cd92d964c965f19632c6bb8d18cec362ad8f2966594de15b05f7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_36 : T0 0x4bd5ca41108440 ∧ T0 0xde2bc5ca41108440 :=
  ⟨ck 19 0x11b2625e36594ce4c9dc5c65a2ccd298fc91ad38cb8b92cd194f13993e34c6b076c8e86f193b894cecce331ca99ca64cb8b49cf29f18b395343a8cf1a325e57838cbc5c6b86c8e651bca6538cd2cf2639359933c9679239cacca4791ec69995333c58b64b9e2715d19c564dc8df2664acd94ac71ac8b63593c559533691b0bde5171ca986d89b29f0d991d3935c98b3e51972970ce3c8af39128778b8f19a53724e3626e37c6362d8b94ad269c1ecac6a39479e0f24db322cbc68f270765877949d0f2358f2919ce35ca565e530b8e70e9f, ck 18 0x33198f258cf1a987565c559562b62f0da387178696ce4a5b1ab85c62e2d5c8bc9391b9257791c6c2bb0f2398e2e55f0d947554e4a9791b2b28f8c6c4bb11b2b2b1cb949c792cb1f198ad8d7933252e7c64558e4cce36273c99499f8988bcab1ace4b4cf295954c678de4999665f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_37 : T0 0x1c31e2bc5ca41108440 ∧ T0 0x3b0431e2bc5ca41108440 :=
  ⟨ck 18 0x1acc8ea534e32b165f165626d132e71e519c9b19b1a78ccca333ca7c38cb171e2aca97952c6565725e472c39ca789651f1cc6ca562cbe2b0e95b2a4b89cc65fc2daa931b38b31672e3636534c69b64d0e95d072cf1a39b867272539718df, ck 19 0x51ca69c58c366791c54cae372587792b195c36792b298d98f946d28f2a8bf2947931cac93c37952663c8b70d8ee52a2d993e271ac1ceb270eaca63c69a6199d7c6928f23c2d95895caf83d252b953e22f269664de22bb11d97c8cb171ae34c9b2e548dc78cb0bc5e2b2ac63d199370e3f2aa54e30e695e52cc58e1a7b2b296e0ed49cc99706e71c3b8d4d28ccd8d1cf1592e5c59e2d193c567472aa5173929b1b8cd4367c98cd64ad1e5459723cbca2cb96317931f164b68d1b64cd0ec69e18f1c761cc6dc956660f96f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_38 : T0 0x2b0431e2bc5ca41108440 ∧ T0 0x1a5560bc5ca41108440 :=
  ⟨ck 19 0x71716c98ac6dc271e90e9574af15a8e5394c728de4b0db23a5e32cb88d95c63c399953c8e0f6473c532e36794b1995ca6714d38ce346c7e350e72b26a4c79dc63964b079e32d164aced18e2d362dca9e4c638bc89e6791c8e2f19d90b3d263332f2363c4794dbc58e3333233978a61b386e2cdcae19d28ba34f91c70d716333f2a6585d079e4cacac6b168d9c655c55e524dd2a8c6c6c667874a6b94c9f8cc6c6565cb2c5aa9670d8cb9c56547e272c8ec9498d9e49bc8e707c9947931f26886ec791b470eb9318f1b8b28c7ac8de1c6f22d86aceb1564678d16725b92c9c71b8c9cbf, ck 17 0xc6b32caa58d5931c6a4fc876b258cce3594ce4d3371398c78e58d16d85b3191bb21bb0e7923b0cf2a6f0b8c6e33492de532d2c69e1ac6718d59c39e546c7c60f318d993c65ca4ec6a790d65ca670ac6d8b729719b919c6c994eb929721e7c478b8e98e532b2707678d51c3939c9672370e38e4cbca39e32b2c6c6398d2f2933631cf917187c95aa3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_39 : T0 0x33e25560bc5ca41108440 ∧ T0 0x6b23e25560bc5ca41108440 :=
  ⟨ck 16 0x22b72993c690f9723b1a64d45661f28b8de1399c790e3c58f885bcc7c639934a79632c53c5578c7478ccb29cab8c7330e7c99962d8ccb32997295c8d87b83ca6ca2d39359f, ck 17 0x2733267263539c3658ec8c6da532f0d2e386ba4f16195b94c6cdcaa5a4d329c786ccc98ec9c8da392f932662e73630ce62cf0f0e1e3f0b4b8ccc672e652d07e1c633c8cf19997870e363786d34ac8e54f28f298b8fc8cea51b1b2668f267264ee534b15e1633d38c62e8ccf3c8e931670d6c8f0b5b1699791c71e26ca739325caa377⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_40 : T0 0x4b23e25560bc5ca41108440 ∧ T0 0x34aaa960bc5ca41108440 :=
  ⟨ck 19 0x9664dc3387933c1b949b0f1e5c1db2471e549738d136cc567a2b1c38d9c8cc3b30de36572398b92d38b3315bf1a866c793a313e1cd4c38a9f9472790f0e963c7195ca9b81f2c3664e3c66713e1aca58b94f2947c47e26994786ca3cbb28d6572a4cd90e78b31fc934725c98ce5c5327a33caa1dc999539516cb929ccf932339538ccf26370ce4f8ac3970e4e3394f9325c991e2f1a2995ce59729b14ae952d94b1ab97258e586d94c5f2496db9342b9634f2279b86c96592ce0f7192d8cd9970b8d1e27656323c6af18e4b963f, ck 15 0x516570bc633271f2a1c578e4b871c3719c6bc6559518f27b299919c8d37871bc694c93678cb28adc71971f249799313e472a34b19b1bc98f26e31ca5718dc538ad2b93c63946e2cce46b17c62b94d8a72c9bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_41 : T0 0x69a4aaa960bc5ca41108440 ∧ T0 0xd409a4aaa960bc5ca41108440 :=
  ⟨ck 15 0x1ac652f239593ca0f12fc43b8a4adc99e712e4a716639e44ce3c378d29546ce2f23a2f1a2df168b651a59c963f, ck 15 0xd1cc38f30b9332f262c8f1e4d32637169e2c694db464bf268cc5e4ae3332e4a9c6729b2a70bf159961e3257318d873dc6a52c6e22f38d1cae43ca1db7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_42 : T0 0x9409a4aaa960bc5ca41108440 ∧ T0 0x3522a960bc5ca41108440 :=
  ⟨ck 21 0x44c956b95c646a719678b3ca63338cdc8e6694b8a3ce4d33c68d4665ccb8d18d9719989dc3a39c633e4d272a59cbca61c2f219d8e4b70ad8bca2ce2cd1e597268d91cee5529a716726538b4ccf1a598e34f2670e9781e72965c997261e9e4d196c6971a98d8d51f158cce52cbcaa539338d58bc946e378b46c533938db2398cf1871b8dc8d595e1cb07b295ca3647634f2a8794bca6c478f18e0d9d9172b2fc586e58acb13694cc6e1f18e49c39e352372bc87664d8787392d2ccbe2cd245e8aa9ec6664b339391ce53782e94e3c2738cd871a4fc93394b32ae2b3e46b264eb295392971c6e2d873b2638b935872e32b1ec629d3873456b1971bf, ck 20 0x12718d9526e53271c3955c67c98d913c70fc534aba4cb0ef2a2ce54b1a6e85729c9964f8c6ccb13a66559919e3714e6b238d93e5458b94f12e721da167c8e46be528f239cc3aa31f12e6948f8d30fc98f186e5695346e5329cae33e19c70c787ca9329fc69870e3c978d46b0da33e2cc938e671a8d91b8f2a2cee465394f13a61c7c693951e4b3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_43 : T0 0xd66c8522a960bc5ca41108440 ∧ T0 0x966c8522a960bc5ca41108440 :=
  ⟨ck 19 0xcb24e3c3b1879b0e719638d7168d95329e531671c667949c59c658c77ca991ce33532ae1b64cc59e1d271b31b94599c6ca37ca4ae4e4667338d9538ca9c99e266c6d13971b32a58b78cd1b4c9a2acf1392ab934cf94698b58caf26694f2598d64d18fc6365e4b16b2ca668d5ca661cdc6338e4c99cdc63f0ea552e329d478c74e54790dcc6c65f24e651acac53b933269c39e42f92c8f25a55c6662e6719a565ca961f88f2362b3933b264a7c1738c3ce49cbf, ck 16 0x63632730f82ae3caa4dc47631ab8dc8cd94786cb7c692ce2d0f176273622ccf18f2a592c599c7f2a5a4d865d18d3972965e545659e3285e55ca6718e659793146bc938cb9991b32bc34ce4a3786c7794c8dca270e7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_44 : T0 0x4c8522a960bc5ca41108440 ∧ T0 0x6c54c241108440 :=
  ⟨ck 20 0x533271a369177298c73199e383a8f298b3f11c64ccf1b19e349f1323d0b3a91b8ccac6f1b247e1cc7261f1e31b4728f94994b8d94b1a53a4f9239fca666325578d2e1b63543927b298dc97872e2671c9a7954d466c38e546e5c3968d29e47c5b8c72b19c6631b236729cb8c8ea5728e65e2b2caa2e5f8ca33392b8b5c60f64f1a5657c94b338c59b931b4991d8f91a1b1b6469d8d38ca5c7b8c339cc8ce64f1985ce470ec91f2af91d18e83e571a29b4707e0f94f2470f95f, ck 20 0x4aca6748f2a349d16e54ca72a6c9b8d37185e31ce2c7633934d199cb94af0e5692738d31c3c99a9e50ce59c392e7329e518e1c7cac8cf89ca6a51b19b1e46c3b0de1f2991d2e2cd392cc7c2e5964ccb0f92733ca58791c578cfca4e54b8b1798b38732cb198e78ccb31e19b26ce3165d2634e7283cdca9651e2d7c16d8c1bccb1a371acb86cc723663c723e4c59c633717c853647cae523c725e919e459c626e472f4386f83c339e43b132e9e333198f28b98e33728ec658d1cf8c36b191f28d2f21f06d8fc614bc52e1c7c3a4ad8cf85c1d8f1a5c71c2d1ab8f90dab2ac9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_45 : T0 0x198590c54c241108440 ∧ T0 0x118590c54c241108440 :=
  ⟨ck 15 0x330c795ca70d918f38f1a634a974e4b256c5d8b4f2669564cb1b196c98cda7954e4c55bc938730e5c9f0b92b382dcb8cac63f, ck 19 0xd0d2e5972a58cd14fc07e329e63278393ca37ca5463b8746cf298da552e55199725879c99c95994be0f18d619cfc994cb8ae54794b0f3953199e5526b95331c1e3945f28f29598a747645cb38cb2570b94fca631ca395b92372c9e2374b2f8cc731cb28c8f4f261dc1d478b2744e3c1e57930cfca69a64e4753394e1570bce546999f2a478ccc5ae58aa5d15e6330e78b16cf8749658c7392ca8bca5f03ce871b8c71c39caaf198b15b28f934e711e6383c70be2cc63b2967392b2fca31ce1cce3319c6e47161bc8cca5ae54e554ec663992b92b39c932f8b5258f1a8ce726b94d2a3724b8cb91a372e31a7370b8d933c543b8d9187ce1c5df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_46 : T0 0x358b3190c54c241108440 ∧ T0 0x66058b3190c54c241108440 :=
  ⟨ck 18 0x2b32b318da27970e39c1cba3c58d399517930f23672e4e53237461bb13564ce347e4a58f28f2579528f2c57196f23391ce4ccb94b2670cf8c1dc738729b1ca56718dc7ca878d48ee499cae16c95c6987197c8e4fc6613c8d39e34b386726633671b19e46b19c63c39e2cd1bc398d58d9159e1ce4726c9e4d1ac631f8cf, ck 17 0x14ac371a6563625c9ca5f1954b39878cda3265e54971f1a4e8d8c9b17651e1c586ecae2c672a798c39c5972659c395919de4b1c70f1a660efca386cb1791cb0e8dcb1a631b791a4a5c6e637926387c58e3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_47 : T0 0x46058b3190c54c241108440 ∧ T0 0x67d6033190c54c241108440 :=
  ⟨ck 20 0x1271b2a4d9a30e3c78c72f2a31e34bc39946791e358ce334c2acb7163a4cf298ee2cac9caa73272631e3e530c5fc9336352a3c8d672c96e4cb386cb4ae351ac99c5a546c78cb1e5c659399e1ca5cac6a5a4ec349f2793255cb0d1795e4d23b238b63342b3f2a52c9e496377199932378ce529cc3ae2d198b71a7263f15386c7913cace4b159bf24acb8ca6e446ce1ad2b869c671f953270e3e496331cf18e3319ca67e2c59c60cf72267c38d5925d91cd3c565332e27654978c66e3465c2e4e97f06e3636167870f468b4e5931f8cb4b194be48e2f1b285e5c64e31f189d9136cac787c3958783df, ck 14 0x131ac6b0e8d5c966264cfc696c95692718f85b19dc8b954b9723338e318de4b44d978c9c3a59e17191d87e49c92e7c5658d32a56e61c71b197286df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_48 : T0 0xcd07d6033190c54c241108440 ∧ T0 0x8d07d6033190c54c241108440 :=
  ⟨ck 20 0x392786dca72c3993349939e54c6a56709b6a65d2694c7ae31c9974f11a8f8c6aca65933c62f2a39e33439c3a5ca6e4cc9999cf0c669789d721ce5887b0d4db9354a8f1ae34ac6f, ck 19 0xd2ac6c6687643d2b954b65635267163c61c7f2952e58b61c6e3532b2672b18f8d16959c70b38b19ce4bca95f28e2ce62e263c65e26ce54b29a9f0cd8792b953ca6546b32598de5632b2c71b1a7c62e395332ca35939e4b2b331a93c6792cb4971b8cb38cc34e661ca70f1bc549e8cdc4e2f251b938cde4cc63c8d9c8e2bb1a4d8c6e53c8d1e1c3721f995f1a563a551668d670e6ce271858e7c4d8792cf0cd868fe34b32693972a86e4cb8fcaa17338d961b1c7394e31e4658cf1a391f92cc6b1962d95945bd8ad29364c6bca53393494b8dc9bc658f0be3318f198b1f0c9d99862e7c538d654ab3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_49 : T0 0x6be6033190c54c241108440 ∧ T0 0xda0be6033190c54c241108440 :=
  ⟨ck 20 0xd2732a8d94d1bc46e1e4a9d8f0e72a863d9309cd8e7c8d9526d28ae32be31536d8a5b8746e470ec8e59cb19718d2b619c595785a5c6f0f1587323cf952b32aa632dc99720f30faf0e58cb2b8ce4b458d86d371654bb864af1b2965c3a1c73665e2d26ac9369b27c56959964744e678c9c5e1b2867726e323cae1b4a1cb93f18ea461f25ca3634f19791c9c69e463731a5c9c6b127a2f872c6ca58e6327c669c59587875c2e51cc678cfca6278cd326718bcb9319a529f1a632e3cc8ce39f, ck 20 0x143b324b0e78597587199ca52d935c2db2aaa4b656f268e353924af94694b961d729caa5b076f196466725e478c339a33c4da54e532f2a38f868d6258e4cb39cb22a77c38e4a794d93c6368ae8b3954636e26679519c6636fc2d878e519cc794cd8967264f86731a2dc69c4d1b6786dc359961b60bb0d6c59e4cc572672b8c731a3a363c9e5319a70e9e3315ca662de519b271953a2b4f2a3687a4c5cf263866c9c398f929b2be0e9b198e30dc967c98b64764cace4b198ec99f1a64be52a8d8697719a629cbc934b9662ce5318df9532631b9c93257c33383e32c99f923cac8cf22b389cbc664f2a52748ec6e4d3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_50 : T0 0x1b19a0be6033190c54c241108440 ∧ T0 0x1319a0be6033190c54c241108440 :=
  ⟨ck 19 0x150e631b47193bc31b8a5e47236392f8c672878de0b8b731aca9652bf2a94b391595761c4c7e329c5b89ca9b2ac61ef26636331c68d8cacce2adcaa3ca691f8ccaca4ce1ce51f9328de1d465c8d85d8b4678cace48ec7c6a6874c47e5b1a4e586e2fc87878aca67ca587635949a651dc6634dcb23c99a4d32e4795c8a7e2cb258e728d7145b917137710f91d2e4f8b4ac2d9c29c3e49771964a7945b378a3714c9e3972598df, ck 19 0x4cb1732a386ce4acb1b718c6e0f32663c39eca8738b2c8f8c676346f0e336494e65b1c9667982d8cf171997c6271d92e54c5b159714ea5e255b06ec4ae567916c659932e4b532f26964ad631ccf28da2ab0f962c7c6864f19e259c794b89df2a6851e6cab0dc66563e299cc6c61fc949c792c5b06f0af0e56e1c5a5789c1eb268b3e4a5cca65ca1e4d634ca719f0e9c667c39332b9927623b254f859c7919a2cf24f12e2cb8cacae78d34a725a518d9cabc31c4e4be51d99473c38ce8ca578d237e46729725665c3398f0e5927c4e4e1c74af26669629b28ad71f0d8cc7267a32bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_51 : T0 0x1c9592a04c241108440 ∧ T0 0x32e49592a04c241108440 :=
  ⟨ck 17 0x26c6c669925e59469b1bc86c791e346e1d92c6d90f0e73c8e31b934678c6ac3c33e1781fca270ec792b3389792b90f22ec69c62e65616ce55e1ca99cac32f19e47347869dc9a52c6ca96e2cb0f8b1b0e372c3e47271b0df, ck 16 0x23accc7288d78c6e2c9c38de0ecc6caa4dc68e1d94cf8c6a3c5878f1ac7c3685d8b3c663a61762d1e3197ca8ce519c678b7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_52 : T0 0x22e49592a04c241108440 ∧ T0 0x1bb192a04c241108440 :=
  ⟨ck 18 0xd28f2398f23a93469c7871b25bc94a5b8caf252b26ac6e4ccb58d273196795273497194fca8d662d869c8f90f2678a70e63e3341dca2cb9637269953f28d8cce4e8ce550f8cb45c64f0e39e1c38e3ca64f1c61e719467c9619c764e4dc6938cd936537869734a6f18ae551a78672b1b946c671a36649d29e4cadc4e634f19392b0f259b929cacf81d98cc7c6399c66a1dc8b8de4a8e2cbc8766346d1ce70f8b33438dcab1391e32c67646e70ce38c999c3dcae30f29c9462be5f2638794ae1b29d8d34966c5a8f1e348794f30e4cf198e3657863c58bcca33c67836723b231e1e473c8ccd48bc9b865b2c6b875f, ck 20 0x319b29c9865e51e4f21c3931f96533169e247c9a6cb934595ce1c46ec87b25e314e34f0e4b5c3c991d9e50f31669c9638729f2a366519dc686ce26cb94cc7e43b4f2a919e1d39271e347136b19666781e722cec49d8df1a43ce34b293a5c6b268bb14c95e4cc39ee3473ca5656930f8b2999d1b952cc6b0db9318772b9518f167239c9663f0ce39438f3917478b326994a3c5bc5b25564ce3331f8726656333c3591c78e4d7931a5cb94a3c5c9a360fc69519c16f872a79729a652e39f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_53 : T0 0x6c5733b192a04c241108440 ∧ T0 0x4c5733b192a04c241108440 :=
  ⟨ck 14 0x2c718e70e570d1e5651c5cb8ce32a95c8df19664cf1691c663e4cc3ae54c9f19a8b96535931c9f, ck 18 0x14a9c99b23c8c7331e1cb18f294e3b2bc994a53ce1c56c9978d382bd2ca3b8d31cb193386c7ca2e636326e53c62b58cae4f8d27268d8732e5c66933c964ccb89bca36543c66f168b8c9b91d5f0d8c3cab8c6c71664c377946c74598de48e386b8ac3718fc694f0d9946c73934f95225f433946e726661b2b1e4d62dc39a634be2d471953671a59e543b463559946cf2a39395c2da87c61c7e34cc3a724dc693f0b4e38c2e54e4e37235c2e794c65a32dca358cf28ec5385b1e638d3e272b1e31cc9b0b5b28e58f266647e266c72632bca98e52e395e3553269c93671b28d664cf0e267f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_54 : T0 0xd4b04733b192a04c241108440 ∧ T0 0x94b04733b192a04c241108440 :=
  ⟨ck 14 0xb45cc653ca8f1387654f1966343e46b8cc6f168e94cd92cd1c95e4b1b1f19366558d3278c6c71978e54c667ca8c6663e38ca9e64d43cf, ck 21 0x1b0e1d725363c4d2e65c6389f2559332ae49ca5cc596e5332762727ca94a5b26c6e2b19b1ae534b2657c66266978579541f478d2caf2aa472ace1ca6cb91acacaca6c6650f8b94f22e792716c92ce561df2639165c672e4b48b792b1b1ae119e571539721d398d72a5c9a50d9e19cc5b3e49c3670eb2a63652d89d94b168d7298e373836dc6a335993364e562c19f1b8c967173e4389e4d4abc2673c658c7662c70e3792c69b15396e4cf298d3946ce4e531c367e326ca339721e9cc995938f19396719e31a634af0ccb85b2e70b887d1b871c733e2ca71c8e57c8b6479334b91b9562c1dca19ee4c8dcca3672a66364dc68cee45658df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_55 : T0 0xdf104733b192a04c241108440 ∧ T0 0x1bf9f104733b192a04c241108440 :=
  ⟨ck 17 0xb271649ce3339594f1a1e6314f8c72d9564cbc90e4f874999789c6cb07e1c725a35c686cf8b2c876c6a47ca8abf18e23c68be33298ce3371c9ae49cc71ac7151723e5c9a558f9348dd26e1cc876c64b395728e61e371a53f05732658d718f1993e487c645cf189d872c99e629c6adc54b29e4d2f29462f991e33875932b3e46b26a5ca99964dc68cce0ec8e78716f92c92f0e8f1c8e3633f, ck 22 0x12d1b146dc6971998b1b2c6a57929c61d9cac6994e370d1e54799e3471b2996591a672e365caa719952e516e3378d2ab2974c8e46d9e334ac6ca4e36370eca65b0ea472e34e32de34ab48ec95344b6f0e539631a70ee35c638d98d8df199934d26cb8a9d615a5caa62f1562cce7951b2972391bc9963590e7178f2b1a4d4f2561b95e49b05ba5346e35c359564b4a9f2a592d9b19313e16d17f0e5172b8ccca69b329b94338b8cf294cdca6637ca634cce6594a67946e4721ea7185f1f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_56 : T0 0x3793f9f104733b192a04c241108440 ∧ T0 0x2793f9f104733b192a04c241108440 :=
  ⟨ck 19 0x132c1e4bcaa4d93939954b8b1e354c783b2999c991f1a1cfc87391b318de46e4a7caa4b8744e173c652de272e518e5c9c8cbc6662749f19939339533e355518e398dcc963cbc6a61b58d3295876792c8d3cb658cc39c7931cc664a794f27c9339931ae0f2cb86d1b3948f33258b93c569e4ccb3246e2e5648dc6cf199b30e8be2ccc8e8b8dc3399c9a564e9e4ab28e2bd26af236a94cce53156e4d933632b326d2790f41da3559d8cd2a336671ac9a67296959a32dc3636c6594e53786cce32730d9570e85d86ec8d3a4b3f, ck 20 0x154d19ca65995cc9668f1a54aeca26e3c34bb0d83dca645b3938af1395a2b36339346cab8d4c4d97c553654e564ac6b2667954c6b2b8b29c39ce32ac386f94d18dc6c69b0ba53f1867592a72ce17466637325e34a9ce4caf18b1ac69c3b0e94e35c68e2c9e4f28e379178d498a7cac45ed92723d1af⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_57 : T0 0x3479e560a04c241108440 ∧ T0 0x2479e560a04c241108440 :=
  ⟨ck 18 0x1319cc665c98e4794c5c9e31ab1f23459b1b1ae526c5b19b929c5b385994f393529caa2d659f233958cb94c61f2579272c96655c939e716a4ce330e5c57ca558b994cd296cac72a332b65e46cc8e5b91c56a8c6e579331b136873d16b198d8f86a393c665ca5f, ck 19 0x1b263c667195664d1e6427b0eb85d9496c9ca5c6353c664cf0e569c4e365e52c6bc16da4b2c99ca972b24db16691cb1f931cca93a5c668b653e23c723c92e58fc8e61b93298e725378b239ec664e4e52664f2732e1c726538e72a5b94cb4a38f0f1958e4d3e1c63d1ca5b2965836a4f724ce364f9436c39a2571bc68e5714b1e31cec4e65931978ce72386e5266e33349e546ae2df25459c9e49b47929d38acb951a65ca9aca6471e4f0e33e496279c3b1e27259b0b73951d24b99c25cce5c365561de2ab2c371f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_58 : T0 0x695341e560a04c241108440 ∧ T0 0xd1c95341e560a04c241108440 :=
  ⟨ck 16 0xd23986ccb855cbc99839f14ce2e3c331b931b84f29e4d437ca4d29e4cc3e512ee332f2929e45b299c627a39786c8ae3f1a992e4b27873871cc398d71a3f, ck 20 0x474a7346386e2d3c66636565651b391b33265f196958cce34725639cae4c5b2c3672339f11b0ce4af9532a718d19f1b88bd1c6964bf2661c72d92bcaa9a29cb278d3856acb2a3c578c995c4f38b25c691b1bb18d8ae36672a6364cf9518e3c6b1972598b2be52c66cb2b23939e0dac6c4e8f1964b97c624e5719678732cb26c96378b1ca64e3371a95c789c6c595ce34d198f267195ca2e69c966c99958f16a64d8d8df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_59 : T0 0x1a591c95341e560a04c241108440 ∧ T0 0x12591c95341e560a04c241108440 :=
  ⟨ck 16 0x725c63a371634b2a672c9b94ce3c2c79269726743e2dca4b28f92d8c3d7264e179493c9b82f394cc971a6cb16e2d29e4d2cae32c61eb0e4bf, ck 18 0x14d2b2cb0e94e4e2ccc6f1a6358d63594c6b2e333c61bb24b8771a8d6654c9a78d3272a6c8d8e9ca9a79458d66b1a2b5cab8cb1c5971bc9990f322cf0b8f6313c63a72598cd6e4cc6719949c9795c998de4c9a4d867398cdc98d8ccf2965934a655a4fc694b19c9f8ab1c9a5c9958a78cc6ad8dc6999652e272b39263d8b4f239479238f919fc595392c3a5b94acb316b4caca9a67291c763334b8b1b728d994dc599f2a29d61cca9ca798572878cee50c9c719e3394d1a5cf07c939562a3d8d1f233b94658e3197392d28f72aa9c527199e9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_60 : T0 0xd1a50341e560a04c241108440 ∧ T0 0x1a391a50341e560a04c241108440 :=
  ⟨ck 19 0x292d2729725b0e9367268cd95e531cf298e6647637264e59c4731b1b8c686f159e372872ce49b931cc2e723978c9cb49c9c4ea32719e38f917332966367197c1ca63564ccf83e1dc28dc59cab0de436cad8ca66653345a9c9ae1ce346f893d18bf, ck 18 0x1a93c6572c67272a538b8b34f1a1a5ca3c8fc9935631e4cb0ee51b2c6c8b9c5a6e4713876571f196525a72e2acb2c68de51761b871b3196719339370e62e2cbc59316794b2c7953f251c7615cb0b7873170d6638af0e4a9cb91b8ddcaa32d8d394b875439cc371698de49c38cb91b652f2568b78cb2aab18f0ce65c55396537251e54b2b652b864e7716b8c99ca65caf14e64ce165cc9963e3383671c68dca934ee31cc63c939c4b9b1959f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_61 : T0 0x34e2391a50341e560a04c241108440 ∧ T0 0x69a4e2391a50341e560a04c241108440 :=
  ⟨ck 17 0x150e43d95749c936596371994bc8c7c8e339543d94d326594b2b9c91cbb28bf252e651d64d23ca8e4b7916c2da3c96595e1c6d0db26594b3c8c78c78f295994f89cc95cca67262ce971f2653a51b4564ec59a35297e49ccb1764d25e3136a3f, ck 20 0xcb1c2e539c8d8ce4ce26cf28e938cc9b38ce46a5c3c6964f461b2f195679518e363d311b9b8b529c59b26c59a392f0e92cb9394d1a5f263539478d633c5964ab17952635f94c6c9853bc6595c98e36c96592b39c9a394ae53f2558b339323c71e4c71ca5659c599c9932e5654bcbc4cc6798cc62e4f198e93e51b29b2999879c38acbb8636395c4e9c65933e4d46cca569c5ab23b0b6f292b8c3cb236e324f332679318dcf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_62 : T0 0x49a4e2391a50341e560a04c241108440 ∧ T0 0x1a548050341e560a04c241108440 :=
  ⟨ck 20 0x31d1c2db0d2b2e4e2763633c598b8c58cd8cf24973c8e32cb395e5549ab1a70eca3a632a5b564e2d8cc72c67c6a4b99353c35a46b667ca8b38b1b8b3383ce1d2a362e70bab0ad1e46c6a6f874cd1a36c867938f10d8ec59ce519d8d28df194d1d9237643bc98df, ck 21 0x131c74598d56631c39f254e5a65529c6339c672e4ac9c3f139599326761c62d952f9299638dd7292b32c5c8de5319c94e593e50f15e34b0d9dca51b8c5b917645b94c89d2e724b8759c99e0ec5b1b25631bca6c699655e1b237263723e29d2af19a1c5971b18e63e33227c38e8d58f61ca278f199e5467262cc5a6f237945b92c9658791c79c64e4e31c9f189e3395e527438e5b18cd95c64de5349c54d932e3337263633f1239c5b32e30f1e318fc9664e6363525ca958f1e27330d9786b48ce716367195661d4f90c7713af192d196678b34a56c9e5364994f18aba3c79151cb8dca91e4dcb922eccc999ca99c9a34de1b23879c85e0dbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_63 : T0 0x34b2548050341e560a04c241108440 ∧ T0 0x69c4b2548050341e560a04c241108440 :=
  ⟨ck 18 0x1c987caa730e64a764ac998cfc38d65872acb199e0f1c339e498672e4b9c9653b49f2668cd953954c78c9cc9c994f265159b9633361b2f8d31bc98b333938c9b2786c3b2b952b94670ea5c8e3f196394e2e271b499cae4372cb8b2e15b1b29f, ck 17 0x31995ca39389f26365938caf2c4e6478d8dca34638e3785c4f4e2acb236e34e159cf28d8b2c99b8c9963a728eb82f4a8cae4e53e2c3cc719c38f827c9728d8cb8fc593358b52972e331671b88e393cb0b63371e44b73c547a4d391cce5531b266729b14d5d8cab39117c9b61a56173179929f0e616dc9a2dc6b856c5c77⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_64 : T0 0xd349c4b2548050341e560a04c241108440 ∧ T0 0x9349c4b2548050341e560a04c241108440 :=
  ⟨ck 18 0x52b2c5383caf2646e29dc8ccd92729e58a8ce728e365385c9f1653958b2b38732599c669e34c9af92a732cac5594b3972939a593e4a58f1a5c658e33933c6561b634671cae33327f12ca63c39e55271b163b8cb2719c5738d2d29672613c7c677298d8cd2e34e4c2f8c6b1a8e3c2f268b333e4965c8d99c8f91b31e1d438f2b94b0e5946ac5b8f16a4cc5ac9bca49d95972a959f2a9329ce2371a7324dc996e4764ce4cb26563c6364dc5b8c659cc728b3c8f94d1a6714e54e372a98ad9ca8d658e4f8cc653935c6a5f, ck 17 0x119ca5568f22d8bc8e2ba4ca6738a93ce4f28ba2ccb8cc65bc99663474a3c5b0f93869c61bca783964f2b38c5719a7078dc631ec9a5728e93f296392716e299b38671a59e554958d8f2a71b2959c4e2792ca6f8c51e5ca664d32b8b95331e5652a533c63f26358cb3393c339a4dc8b2d98e364c8ddf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_65 : T0 0x3469208050341e560a04c241108440 ∧ T0 0x694469208050341e560a04c241108440 :=
  ⟨ck 18 0x468f2ccc1d4e2d933932e16ca9dc38d878743ce1c997272b19649e31b7874c38f847b496363e332b1b92cc96dc63298f65587635859c749e470ec71e4d2a68dc658ce4f1963398cf90e2f13a72c5bc391ccb2ac369c8e58d8b71a4e598f92d31e3392d2658cb39c567ca5913b91d92a9d9233c5ca6c692eb94a5ca6c56a3d8b1e16730d59f, ck 15 0xb2cc6964dc5b1c64ca38f193e330f2ca5e4d1a539e263c2e53c38d1e57251cb91c59e43cc59bc36e4c4b7158a78dcaaa633f1338b2b9316e31b692725e18d31f19c3f264ce35191af872c65e2b1b1b2e4c61ec4e7166ca66e5153c98d89ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_66 : T0 0xd0494469208050341e560a04c241108440 ∧ T0 0x19f90494469208050341e560a04c241108440 :=
  ⟨ck 19 0x6b1b1b18e1e52e4d72313e531e5ca29e6561b2cc66e531ae715632d39c98e4e5932c72a72f24b932b943c5ac6b954c9c9e52ccf29663992d0f8cb38d3331992f8c674cb16678d2c6c6b2c665653721b66ca659715963e2c6d195b31a53394e3c6932e7948f19f1991e32b1b92c6d89c667067a53e534ab19b2f246c71b265c65e529ca9cc569c392e5c66578c9ca678c2eca66563c52d8b67c69630ee4d2e33389699c6699c670e665f, ck 19 0x346c5a71670f21dac9a562cb62d9395c6332b26ae5329a9c5712e62de32c327960d6cab2bc65f168cab6349b94570bf152c78cac4b69e2dc59919ccc34ce5392f198c6d95a4dc96978d26b0e2e725c69b945b1cc572c571a66ce31c0ee59c5bc61794c74e4ca6712f925c59b195e51c6ccf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_67 : T0 0x3471f90494469208050341e560a04c241108440 ∧ T0 0x2471f90494469208050341e560a04c241108440 :=
  ⟨ck 21 0x1cca3728ba724e36372998f2391c9970e2ad8f289e578a37471b8b2664d93998db945c87b193c64f94c70d94d9f2564ce2d8e2a672d315b2b8d195e554a731593955971af26338e2cb8758cc63b32394d9c69ca6394b2e4b29c9b8d4f898db4595c999e16c6b326a4e4ad92cd9f29919e4a78ca3e4ca5e54d18b593771a499cae1b30f19978e31b30c78b3c6972658d8cf1a595e31b22b8e5c8e3399339e472b1c657197296789c997149ae964f138ce532ce5371346e62d3953319e358ccbf, ck 21 0x47169a4caf2a53c64b95487ca69361d3c388f8c6d2ae31caa32f26673e4b32a3722d8cf285cb8dc38b8d1b7954a60ec9e70e78c695ca962f1671a8de46d311b648f167c3a39595c0ee4732d73c3a1b8d35156995d247966252e5cbe532c9665c69936538cad49bc94ea29e58c8b571a9e54a674cc7299c8e2f1aa8b963952f94d1d25b29c9a36361b8d3e31c98fe26d4a9b2ac723664d293caf1952e1e4cb2b92d3ca39654d3272b2b8cbc6e4cb3458673c5a327317f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_68 : T0 0x6952c1208050341e560a04c241108440 ∧ T0 0xd38952c1208050341e560a04c241108440 :=
  ⟨ck 16 0x50e33b2670c6e36671a1ae52b97232c5e4a795c650f0e9e30f12f8728b2bcc9c5985e31f18d505f65e19716572596656277c8c72cc8f8cc658e26f0cb8ec473e0d55e26d14dc39f19a31e19e43cf, ck 20 0x545599729c5635c398d1c3a71bc9a4a974a78c72a4b9273674e21b7561b32c359c9f18e0ec6e35123e1d6f168e33499b8cacaa764a7716a1c9791b462f41de4a64d7498b2de1b28dca3ca8d38d931b93498cf15973ca89c6c6e5f2519e51ca7386ce1998cb8f0f8d18f2c63e32d18ec6972b29a332c9d8c99df256328bd98c5aa4d94c6b17c6946e34b9c59ca6333e48e9716327d0e1d8f87499cd2965c3587e472667285bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_69 : T0 0x1a5938952c1208050341e560a04c241108440 ∧ T0 0x125938952c1208050341e560a04c241108440 :=
  ⟨ck 16 0x348f14f2a6ca564ce4e50ee1acc69972f24679538d2a732b8a5b3ca98d32a78b4cb1b9327278c99672f168d653658d1b8ccaad86caca353c66738cacc8bf0d8ca761795945d8cb2725c8cae3c87c667265e3499c666718cb9e43a2f30e72338df0d387a2d83b4f, ck 19 0x31bb170d2e2a97c8b29e332a68ec791a72927a552de345b1c695e1b316ca8b72a64d397873169493b38c5cf2a2e4c6bca3629df2534c658d78d2b8ccca2dc95395e51c66c5b2539c4e559e2b52c993c666a36349af85b2b1c8f1728e8ec3a99ca62dca598e65e2b439c926e7236c9589f1a69a2df19558e33632c38f1a6a58e1b723a1d8dca2bc9633994e4d36531b2c6e499565c6e41fe271a1e3c8d9c656c4ce465c6bc9a61e7ca92b9319e556399555298f8a63a4af0e4e1d4a5e4d3259367ca1e2ce5463be48f21a79d252c678a71e331f12d1e2a738b633c6398f9065e372a4c5b91d8b5635394b61bc38df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_70 : T0 0x6942c1208050341e560a04c241108440 ∧ T0 0xd48942c1208050341e560a04c241108440 :=
  ⟨ck 17 0x34c4f1a371647c99991d8dca6587392cce2b19ca7c66631b2acb92cc4cb8c3bc4b671a72a9e2725ace54718bc62e637c49caca792c1fc39949ccb92cc6e51b6332c6719712bf, ck 14 0xc729693ca32b94ce4b1bca65931b2bc391e4d5c39961c8d876e2b1b30e5638bc965339d922e569329b1a7945af28ee3199b1a0edaf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_71 : T0 0x948942c1208050341e560a04c241108440 ∧ T0 0x346ae160a04c241108440 :=
  ⟨ck 20 0x1c9b0e33871b19c398f199ca4ba65594b93784e2d93c5b8cb2b595465ca9c6691ee172663631f22c6793726699f0ea54c65722f18da55e331398d70b93e0f0e4ce6c57294d945be26d0f1c9965c8cce5c58adb2693793526ac2cbcac693a9c5956964dc9636723699478acf1a39564ce36346b1639e2731b14c9dafc9659331a64e173c68e6794c6ca84e5b1b2e3e519728771ae29c92ce3c3a72a99c94e7caa5958ce929b1a4e5978c72c65c7239978ac5855b951b72664a565e1d4ce32f26349e31f1a938cb94be53132e2d6c65386ce32bc6339c6a6f, ck 20 0xbd2c66371c4635e3299f299478cac3a764af192e1e42bcd25e1bc93a563628f1e2ccb929c761b45ca39f2598c367495b26e32e31c5b870ec93e4c92d89b2599571f2a34794e465c371bb2563592ab1e169398b729f0d637286e4de4564c7a34e531d8c3cf19591d193e3c58f1954e0f49f0ada4e4c69f8b16a71a8d58759327296f11b27a30f3cbc64798d32e2d8c969a67181bcb91a9f15389be0db15b187b078b70ea327c36633e464cbbc8b394786b0db950f2372339ce258f8d51e4d16732386d98ce3c1e8f92c370595f8cb4acaa3c1e49f1718a7385ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_72 : T0 0x67c46ae160a04c241108440 ∧ T0 0xd387c46ae160a04c241108440 :=
  ⟨ck 18 0x5319349ae4c65d8d47372994ad39253dca36565c64ce11f1b139e305f1c4e3a47e49b255655f18e8b0ec3578b0e5c66c6b964dc1d27a28e1f95262fc5a34e50f8d2c396725f18e641f48af22d691d8cd3e1b30e4d1a7e16d1a9ca8df28e2b91715e2d9351873c5a56391994af92a9c7e2c6ad14f2a59cac8b91f1a32b363f, ck 17 0x36725a269c1e7730673661b195e0de2b2713879c9f06c74ae471b83ce1b6271c6334b9397294b33c9a564b1e29d278e378a8cf43bc43793165c4d3b938b325652e6353c51eb92b3290edc8d93c51b63329c5e36546f2591e2dca33951b632d47e471a8f2a323f23a9a4b8ccac54ee1d33ca5a8ca6ca6e326cca3e354ca94e7f1a98ac3e52c338e78d85c8e1e13f1998b2c6f2e1cd1a94ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_73 : T0 0x368a91387c46ae160a04c241108440 ∧ T0 0x268a91387c46ae160a04c241108440 :=
  ⟨ck 17 0x331cb16631b972933316732c2b93b8d49c8cdc3a358cc6a6f31e322f0bb192c7b8a71a72c59357ca38b662e3331c7a2a562f8b31715f, ck 22 0x49b329c3952bc9929f2691794c726363792a567187957ca99594671e51cce2730e3f2a1c7a50d8f62398be519e46c725c713646cb873c978d29b1cc9a1f0d99538dc95c4e530f87322df28d8cc6c9b90dca70e716661f94716653e4cca0fbe4caa34e2d43d587926f09b3933c464e5714e5e5c9a2fc51e4728f8d34786c6cccaa38cdc6a394738c72af071e531e3171e2c34b633e3436b18cf8d2f8b258c9b8f14a59e370e4f09b1e4a6e326cf22ce53f18a5c65c2bc8ab1e279472cb23e50ef292e1b7925c634f1991e1f23645e4cac8fe4a72c93631c67c4b38d1fc8b167279272ab9349cb2ca2cbe1ca5c6e3532accd1a8770ba4cec93995c61b9632df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_74 : T0 0x69356291387c46ae160a04c241108440 ∧ T0 0x49356291387c46ae160a04c241108440 :=
  ⟨ck 18 0x151b321db0ce314f2b94673c1534e78b38ac72c8d94fca5299c398d3c3998cf90e57239c98de4c9c27631f1596526fc9297866a22f27ca349d1e933c9a3a34f91b52c83c6e57c91cf19a0f2e50ee54b18ccf1b92b234d8e1f1e4d253c83e43f21f1662b963f, ck 17 0x13cc68e587c39714d93318e59794c670d39719e270e786cacb1cc29f90f0d659266f194ce519b1a38d9e2c5b8acb267165cf1a3af20e719a5e54b266474f93518aee4d2c99ca1a739cb24ad9b1a31d8d7c3871c5a719c3719e54c3cb2cc94ae631f8c2dc65c2e8c67c8709ecb865e519c9b26a57c639465cb8d6233c6655b7262e6359654cb32be43386f2716a1ce5970d947953c94ce1e8749a7ca59c2e65718b62b38d83df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_75 : T0 0x256291387c46ae160a04c241108440 ∧ T0 0xde2a53c2e160a04c241108440 :=
  ⟨ck 12 0x6cb3198ad19b1b949b28ce1d787253f, ck 15 0xcc38d70e7299a31d90f14e3cf1634b1f0e1f258ae4ac6e2b4a65f0e90f278c5d1ccc5971932ae32fc2e3594c65b266678d259873c65b7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_76 : T0 0x1c01e2a53c2e160a04c241108440 ∧ T0 0x390401e2a53c2e160a04c241108440 :=
  ⟨ck 14 0xc3c68d3c33c98ae49d8ccf1a658cc67288fc2e654f2607f8cbc8d94e61b15f167, ck 18 0x4cd2cb199b29c4ae1e4b8ce32cb62b718e52d1a9794e918bce2a8f865cab95459727292df29a934cd38e3328d95713e2559c3ae487ca5d28cd9f11cab178b31c6cc3398e7133b91b53161acbc36e172ac9a70971fc3b⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_77 : T0 0x71090401e2a53c2e160a04c241108440 ∧ T0 0x51090401e2a53c2e160a04c241108440 :=
  ⟨ck 18 0x464b395ca38b63638ca7133ce4bc96532e34a71a9c5af2366652b38cce5546c699c63e469ca634f2ae1b29b16978c7256327c5ca638d2b8ad932b3195cf82dc6ca5a664b71a357ca986b393178d63272a539c8e3593c965331b94c64df1874aec959b2a8cde1b0f1c5938d1f19873ce439c32e7194772770e662d26746a3645f0e3978b46ca6c4b71936a4d23f8ca958dc9967c992ad19ce32e346ca792cb872c5a4e65c1d69ca5349e32ca79499c9a53e327c38ca9b9364d1e5c9664f946727163478f28738cb49f1a786cc6a955c98dc64e8d3f, ck 21 0xc661dc8cec663633b3192e65723352a6865cf29e0f16e46b22f1b85c71ab391dc915633e4d276570758c9d2c96c378bc64f258e1d1d317c3269e2ac969716e296339724e35e4a8cf1966f287399326b2a71b91972c99ce1c39c3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_78 : T0 0xd38a53c2e160a04c241108440 ∧ T0 0x1ad138a53c2e160a04c241108440 :=
  ⟨ck 17 0x111ed2a50f995c62355c365572599cbc591e16e2adc6698aa5b64c78ac69c6c63695391d873c9c938d8cb786b1e52f1a13e40fe4e1d58b4871f06f0ce54971978ac70ff, ck 17 0xcc95ca7236361d2786c72638e3f1c4d24671bb932f247863d13b878d24f18e3c8e332bc995b8f1a964ad8aca27c65c6794a0d97a71930b9e563079cbc658f8b4672636552caf269652b4e8c678b1659e3c4e96171b372653172bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_79 : T0 0x34a2d138a53c2e160a04c241108440 ∧ T0 0x68c4a2d138a53c2e160a04c241108440 :=
  ⟨ck 18 0x174a6c70cb991e5ac956a363936171c79331c1d93e467192f299378b2b1a3f24d4e50f654a6e46970d8b634cab6349caf0cee472b07a1b8d3871c78cb2ae4cc38af2b61b1cbc6a4ce525e4df07960aec63791b19c66656333c6991e349e3433c9b3ca8e327e51c636711e47cb8c9cc98d0f6523a5e342dcbf, ck 18 0xab19066f8c38e7948b67c558ce5c94d286cf8b32730f9338b17154d1f3269933394699cae2a5d1bd950f2958ce78711f0f2b914e718e3c68da53631ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_80 : T0 0x48c4a2d138a53c2e160a04c241108440 ∧ T0 0x1a554a603c2e160a04c241108440 :=
  ⟨ck 19 0x10e71a1ae5c4e518db2a93c91e5b938cc6666726e1cf0e36361c9c69cf298d8b589b1cae34d1ae2b1e1d46570e8bc7c66a4e951b94b2b91caca65572566e34646de4c53b298764cf2a926e54ce3e5271b28ba4b651f139392d6561cca6ac9b94c66f26a528e54fb872d1d19965652bc638d3361e474bc4e25b39f23658d2732732a6a7838d3c64dc6a59478753ca5934a78b46f2a5879c395967932ca5a658b0f8cc9677251cb39397078d38d25f11e361f871ac93c8c9e3c63932c933c3ef2538b3934ce4ac93e1b1b4999794998f259792c39c949f25b2361a77951c3ca1f29568cf8cb1b31a58f0ce37198bc9915c9792a726c9bf, ck 17 0x9d1a2f4686f18c8f931b8bc6552a58f2a987e23ccab131b99e33119f270dbc364d4d951c99e1cb38c99ca93378c5b1b4ac95c44fc387bc959645c59cb2b2639e4c9e529c59c8dbc6698e519b0ecab298b2cf2594e4e4f94659c36599338ccd8aca372af26aa2f294c6fca98cb2c61be27198e37291b9e1d2993ce4b32b239539c58b3b1a9652dc259e3561b2e473e324e70d39971c57143b62659df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_81 : T0 0x3472554a603c2e160a04c241108440 ∧ T0 0x69a472554a603c2e160a04c241108440 :=
  ⟨ck 19 0x498c7c1e6c4bc3368d9c5879634789cc72a59e332c59b8c65d19e3278cc938f21e3cb933163ca6572a971a94f11e5e346cc8ccf1665655f186e4d2ab913ca3a78749a6f0e66561c9c593e3453978c65635f2684b7391e4a99b1a4c75c691b70b1e4cc6786be1b1acc6639ca6552ad866ce316f85c3c2bf1653256ce4b27392cb299ce2363c5a5992f2e4c5b1385c979c794d19ca9c98f8d4b2724d87caf, ck 16 0x11b0ecc8e65654738d5c89d61c9f0e25e3c58e46cc4f8b171e7254c78d469793271e54726c8cd9caa37c6591a9f06ce68d58748f13b86c6a8f9498ec2e6e4b346794c67138ce72f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_82 : T0 0xd0c9a472554a603c2e160a04c241108440 ∧ T0 0x90c9a472554a603c2e160a04c241108440 :=
  ⟨ck 16 0xc394e4c7c662e724c7951b3925f2a55a398a53cc5e543a58f1cc538ce543ce31ae89bc64b266ce58aabe2b30f24c79ca3393c2ce637c683c9c78d279271c729e4c98cf2b1969596392b4bc566526b70d999f, ck 21 0x27256c1ad1975a26ca3726f2952c5b19ce1ce4bc9598b8728da678d13c633c65e4ac95591b39c1c7aca8d197915b3916d4a727165cb298fe1d32c3b1a3ac9b2876c6334ae52b2e534b9532987ca99c9e52ca764720ff9472a1d67187394b8dc8dc658d61a6f1935634b98d46d3c2b64738d2f261b3c69991b1b91a3b4e4c3cf934cb3236346f0e97138788d2e725d945b4f1a68d64dc8d64c9d3c6a93a31e4b7c5333999155b1e356318f0bb95529caa99559551b2f09e3794a36732670da62c72bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_83 : T0 0x1a314a603c2e160a04c241108440 ∧ T0 0x34a2314a603c2e160a04c241108440 :=
  ⟨ck 18 0x96c561bc68e1bc26e538ad14dc1e69538f07b949b18bc99e4d0b71a6177ca58b394e2e2c946ca3f84e51bca2e1cf91c746a729593463716f2bc592738d8ca3c98f95470795e263c78b2d1a64b0f2e70dae172b1b26962b58f25956593178c9974c65bc63653e1cc6725958bf15364d91d8b0dc3672e318e3978c637191c2dbe1c92b666327ca61e4e7259953e531b0da53ca4ec698b94b619c5b1f0b92e2b2655ca6f195e259b195c8cec3395f, ck 18 0x472a371c665716872c6bc92e8e53871d8b4e33c8cc5e548ece38d1a71ab8d32a6713b8d28e3c48f665726543b964de34c8e716398998f33c98ce46f22d93e34c39b1671a4ec6386c6e338b33c69594b159f2538c7874e1cb2c69d951b43fc394d19c663c5a78347e1e3233c952e1ccaf186cdb2631c69f187c932e19e2f951b2b0f1995878b2bc6654f8cd0d8bc38e653c6b2728d9956328f31a94f3c6658cf1658792736551bca31378cb2e4e327871d2f872a8e7265c698e54df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_84 : T0 0xd7aac4a2314a603c2e160a04c241108440 ∧ T0 0x97aac4a2314a603c2e160a04c241108440 :=
  ⟨ck 14 0x45c63634794a3cca6e34b1b8b1f28ce52e4ccb9349b946c99c8ee2b271c4e6c56332c6e33329ce5f19a49e359924f3265978b51aca37313c68cce3192f793156c6f, ck 18 0x47272ca598771638f19a4d51b94d349c78cc99e1ca7caa5638ce4a93cc6728e3ca2ce392f83c397131e36647725668f8a3b331ca94e718fca38cb96274e552b2ab46395e4a3b8acb24e89db935331670ec9c5aa4d398f0ce236c7863cb25e3c6a54cb9963e4d29a49e28dcb93c68d61b92f0ba1cb8ccde172964e33d324d995965ca526799c3998b8e5f0b6478cb3392ca5b0e8d87713cb93331aa34ab45e1f18e363719937946c8f24e68b9c693971961ccf949c8e35392dca92e2718e1b794cb391cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_85 : T0 0x4ac4a2314a603c2e160a04c241108440 ∧ T0 0x19a580603c2e160a04c241108440 :=
  ⟨ck 11 0x5079c6721e27227c785c718e37c9aa1c6671639793299c647f, ck 15 0x4b265393a3338c7955133ca964f259362de4732b4a6c8d3326f28791f933247caac9a7c6a394d1b634cca59c8d63c8e4e4e3e4b1b0e1e70d9a337251ba3c992e704bd26e51e52df294c79632a953c671965e4cb18e4cd8cf185762f28d2f8d1cac6d137145e38de4987f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_86 : T0 0x3281a580603c2e160a04c241108440 ∧ T0 0x648281a580603c2e160a04c241108440 :=
  ⟨ck 18 0xd22cf0d650f1b266463ca7e2cac72ca1ce326f24f93270eb23c7294c7932732f2659f291b8ce4e34e0db630f1ac7919cb1b0de516963479634fc65a9552e1d2a466378c56cc79728d51b15e23cbe1c6cac31768dca62acf8cc6ccb14d9c3e4d295a353c1df, ck 17 0xc670d1ac978ab29c8d978cc38ce33ca653e49a71278d164f729994e174c67237c2747938cdf294e338b2b8b1e30ec7258f1c664dc64b2c7c686c9ae4c5be46c6c5636339394a651bca678a72f191b8d2fc98d4a762d92ae46c9c64cdc9856dc4d996549cf1a4c6d3b6332cf253632e546e163c32f94b18e392b8d85bc8e6386c9e2b5ca5978c3b12f10ef9507b25398dc33930f8f8b49c69a4e26c6ca654ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_87 : T0 0x448281a580603c2e160a04c241108440 ∧ T0 0x328b2180603c2e160a04c241108440 :=
  ⟨ck 20 0x10f1c391e30cf92c52673e50e1bca38f91d92b2cc4e795272a651a4dcb8b3164d89c6f298d71f1658f2a561cb72598c3e393e1c527c99c6a1cf26564b25cbc36938e45cf9270fc36a666947949c5c728f14e2c65c3b8d5c949e37932c9478dc67c933945b16999e328f19b8b31a332657c4d3a4b618f70dc691bb8c714e2cb8c6c99f168ab8d2f94cad0770e72995f, ck 16 0x4ccaca592b9c670b8cbc63a34e4978cf2a36549e546c347f11a6d8c78c637c1e395158ee1d92b3136371a3e4caa947c671998d9706e8d859ce31bc98672e5362c99c9cbc99394d634b652b2972df11cc9b619cb233cb3935923734671a2e53c6a631d873c873878593de32ad29954e5299cec6349e1ad2a3ce2bc9a0f38c9b1ce34f94672686cf318e86d87c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_88 : T0 0x64028b2180603c2e160a04c241108440 ∧ T0 0x44028b2180603c2e160a04c241108440 :=
  ⟨ck 18 0x5cc9a8c99e1e54cac9a7b1179297932b246f0cbe52671b19956299df1694d2b65258f394cca7949b7196589cce326718de332cab2363f16929ae8a7270b646e37614f1c562e4be5216ec1d58cccb4a369b258f8ab1dca5364b4c7e15c6c2e549f29398d33c63595e457246b632f0ec538d32e32c5e53ca598e364ae3394a9c7196723729277c4e85b4a64e6792b331ab634acb8df, ck 18 0x48db1a92c365e71a8cac9b932c694fc94b8d83cd8d32cbc98b31b94b8b3948f25b256f19465c96a3e26ce43c3c994b9c96a43a59ce333c93e2719c8d3b19c81f163e1df139938b8b13d9271adc645a78b642ee24e336c6727139e1a95c8e6359531acaa673c2e8e6949c672f85721e565b1b269a338e4d34c6a72e47f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_89 : T0 0xda2a53432180603c2e160a04c241108440 ∧ T0 0x1bc1a2a53432180603c2e160a04c241108440 :=
  ⟨ck 18 0x150dc959c6639572c65728cd723aa3958e42e7265e34658d78c871bc72694be1c671a38dc9f268d8c3b8d924f25c37944cf934a9c9933f0679632964f8b292d64e4f247c4b9e2c73315c3e472372a8b98d1bc69c8ef24d8b91caca714e98d5c6a61be5463f, ck 14 0x1ad30ace34b89c67c653467856cf14e389c6f198c72e1d2e27158ee27167c6a4751c38de458ec693caa31bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_90 : T0 0x13c1a2a53432180603c2e160a04c241108440 ∧ T0 0xd58a53432180603c2e160a04c241108440 :=
  ⟨ck 19 0x12b32361b8f0e961f49b24e2b8b31af19863f1a561d86c37946ce19d46963d0e91b1b33e32c691f2695c6a5c3961d98cbe515ac4e46b8f11c76ca8ec8e385d8f0c78cdca616c7394b4b6515fc394e5278ce45c6794c9c73384eb29c3e4c5637391c9a5a363c3a25d652ca5b16ce1bc8e70e5985b2be517194dc61c8f91b3ca38b1ce3ca52b8ec1ef062f38c70e4bc6c1f8b278734ab8630e98cf91bc4d0e73938d8dc662375e468ce32b3870fca5a31db156338f8641f3c8e92c5e7298d9c4cd8cb93185bc9f0ea1fc92d8d3649b25d931b26c1f26a5934cb278b2e5ca8e3278f94686e662ccf1b8d319a372f, ck 19 0x9cb1ac72a475723273c713962cf2a294f41d879e319c5687e349ce5546e29c995399ca68d5c8ae4d725983c6d9f2a94d38cacb25c1f94d4b1d92726d329953195f28d4fc9594cc792e4d8c674a2e55c6e1c65e1d4a64b392dc66365664c373c43ce496d919b323be31993c5a39ca5989b358f0e9e4c6cb24e5ca3f23598d6332e3330b6e392d8a4bb18e4ab7195c39e31a70f0f07657232f28de47183c738c9cf1a3c37163395e46ca87673c963a652b8c6c99ca7838f2a47ce4d925a2f38d4a6c9993e54b31b191e93707c1ec4b8e2c697e19631e4d947c8d9332b9531b1af23339e2b32d19362786ca6dc64e1cb907ac6d946972c69b8cc7c527952c795f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_91 : T0 0x1a7158a53432180603c2e160a04c241108440 ∧ T0 0x127158a53432180603c2e160a04c241108440 :=
  ⟨ck 18 0x531bc39c65665619c6f156b198676195370e3b91b239c59672ca598c746dc78ab24791b2bf0e3634a97437872a9e1d949730b97259a591b0ae9e17721764e50dc5ca9e0f18fca62e932b19726d8d4c6b5e2c9370c9a9ec19cf82da4f133a34678d2665f2a1e1e325f0da390aff, ck 16 0x1c2e54cc9e4af2a4caf2271e53c8e163cae563470f2372bca319570f0c1fe1b2e0e712e721e3e532cad08f8f195646e266cf2338c6f2a5317f1a6398c657496c56c5a5938f8cb0d9ca1bc8b6789cc9c8b951c9d93238e7931a595f24e46d938c71e42e99c8e7e54b326c68f259594932f21f25978c5b3ca1d19d8ce518e2f64ae0d92fe31c70c79636d266358715e4c6c5e4d0ef2a89d9549ce4c994f8ccbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_184 : T0 0x23432180603c2e160a04c241108440 :=
  ck 20 0x26b0e1acf316938e31c7079a53e2cb299c67197866c6c558f13994ec64e52b8d46f22d6791b42e6719465cc6f16392d0db94e37c389b1e354760db29392b2e52b72a8e61f8c7326562cd2f0e3617c6a4ec339343b265e236d46a56a9378d06dc69f291ce4c74638b2f19721ee19cabe2b232b32e2caf1a52d8b13cc34bae58d2ac6654f7298e4749e3191bd9196f91a31e62c74f1964ac5acab3c8d28db1e2aca79258cf2ae4b0ec59df28c6571b8e1c65ce239c8e2f863c34c6e319a3770b7931724ae3c939f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed0 : ClosedState 218 (red0, blue0) :=
(br 64 (br 78 (br 90 q0_0.1 (br 91 q0_0.2 q0_1.1)) (br 100 (br 88 q0_1.2 q0_2.1) (br 88 (br 124 q0_2.2 (br 94 q0_3.1 (br 115 q0_3.2 (br 127 q0_4.1 (br 130 q0_4.2 (br 121 q0_5.1 q0_5.2)))))) (br 94 (br 77 q0_6.1 (br 81 q0_6.2 q0_7.1)) (br 91 (br 115 q0_7.2 (br 127 (br 79 q0_8.1 q0_8.2) (br 136 q0_9.1 (br 121 q0_9.2 (br 130 q0_10.1 (br 82 q0_10.2 q0_11.1)))))) (br 82 (br 92 q0_11.2 (br 90 q0_12.1 (br 93 q0_12.2 q0_13.1))) (br 76 q0_13.2 (br 85 (br 90 q0_14.1 (br 80 q0_14.2 (br 92 q0_15.1 q0_15.2))) (br 79 q0_16.1 q0_16.2))))))))) (br 66 (br 72 (br 92 q0_17.1 (br 120 q0_17.2 (br 134 q0_18.1 q0_18.2))) (br 80 (br 100 q0_19.1 (br 82 q0_19.2 (br 76 q0_20.1 q0_20.2))) (br 96 q0_21.1 (br 48 (br 76 q0_21.2 (br 82 q0_22.1 q0_22.2)) (br 104 q0_23.1 (br 40 q0_23.2 (br 120 q0_24.1 (br 32 (br 128 q0_24.2 (br 144 q0_25.1 q0_25.2)) q0_26.1)))))))) (br 68 (br 92 (br 82 q0_26.2 q0_27.1) (br 94 (br 72 q0_27.2 (br 104 q0_28.1 (br 96 q0_28.2 (br 128 q0_29.1 (br 136 q0_29.2 q0_30.1))))) (br 100 (br 96 q0_30.2 q0_31.1) (br 82 (br 90 q0_31.2 (br 93 q0_32.1 q0_32.2)) (br 91 q0_33.1 (br 85 (br 90 q0_33.2 (br 98 q0_34.1 q0_34.2)) q0_35.1)))))) (br 72 (br 92 (br 94 q0_35.2 q0_36.1) (br 94 (br 120 q0_36.2 (br 134 q0_37.1 (br 176 q0_37.2 q0_38.1))) (br 88 (br 74 q0_38.2 (br 62 q0_39.1 (br 89 q0_39.2 q0_40.1))) (br 85 (br 74 q0_40.2 (br 77 q0_41.1 (br 80 q0_41.2 q0_42.1))) (br 82 q0_42.2 (br 100 (br 89 q0_43.1 q0_43.2) q0_44.1)))))) (br 76 (br 98 q0_44.2 (br 100 (br 48 q0_45.1 q0_45.2) (br 102 (br 88 q0_46.1 (br 48 q0_46.2 q0_47.1)) (br 96 (br 62 q0_47.2 (br 52 q0_48.1 q0_48.2)) (br 95 q0_49.1 (br 104 q0_49.2 (br 99 q0_50.1 q0_50.2))))))) (br 80 (br 100 (br 146 q0_51.1 (br 46 q0_51.2 q0_52.1)) (br 118 q0_52.2 (br 115 (br 98 q0_53.1 q0_53.2) (br 130 (br 82 q0_54.1 q0_54.2) (br 124 q0_55.1 (br 127 q0_55.2 (br 121 q0_56.1 q0_56.2))))))) (br 88 (br 60 (br 71 q0_57.1 q0_57.2) (br 52 (br 74 q0_58.1 (br 71 q0_58.2 (br 75 q0_59.1 q0_59.2))) (br 40 (br 70 q0_60.1 (br 71 q0_60.2 (br 78 q0_61.1 (br 77 q0_61.2 q0_62.1)))) (br 32 (br 74 q0_62.2 (br 75 q0_63.1 (br 78 q0_63.2 (br 77 q0_64.1 q0_64.2)))) (br 36 (br 70 q0_65.1 (br 74 q0_65.2 (br 65 q0_66.1 (br 63 q0_66.2 (br 71 q0_67.1 q0_67.2))))) (br 44 (br 74 q0_68.1 (br 78 q0_68.2 (br 75 q0_69.1 q0_69.2))) (br 74 q0_70.1 (br 82 q0_70.2 q0_71.1)))))))) (br 92 (br 70 q0_71.2 (br 62 q0_72.1 (br 78 q0_72.2 (br 82 (br 104 q0_73.1 q0_73.2) (br 86 (br 73 q0_74.1 q0_74.2) q0_75.1))))) (br 60 (br 82 (br 120 q0_75.2 (br 128 q0_76.1 (br 144 q0_76.2 (br 136 q0_77.1 q0_77.2)))) (br 78 q0_78.1 (br 90 q0_78.2 (br 74 q0_79.1 (br 70 q0_79.2 q0_80.1))))) (br 48 (br 82 (br 74 q0_80.2 (br 71 q0_81.1 (br 77 q0_81.2 (br 67 q0_82.1 q0_82.2)))) (br 70 q0_83.1 (br 74 q0_83.2 (br 86 (br 94 q0_84.1 q0_84.2) q0_85.1)))) (br 96 (br 52 q0_85.2 (br 40 q0_86.1 (br 36 q0_86.2 q0_87.1))) (br 100 (br 40 q0_87.2 (br 32 q0_88.1 q0_88.2)) (br 52 (br 82 (br 104 q0_89.1 (br 120 q0_89.2 q0_90.1)) (br 86 q0_90.2 (br 78 q0_91.1 q0_91.2))) s0_184)))))))))))))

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

private abbrev T1 (z : Nat) := C (follow 14 (red1, blue1) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_0 : T1 0x6f146 ∧ T1 0xde8f146 :=
  ⟨ck 21 0x126cc958749a71e34c5b14c56cd99372631b99979718ccb90d7c49ccc96726c69e9456d899c59b1a363e395ca4718dc2ed872a95974f1664e86b19c8b8d8d26e272bc9e461f1a83ec64ae563f, ck 18 0xcecb07656166678752c4d970e5f18e4b398749cab8c587c5a6d91dc6a3465dc38e611ec72ae0f172ae53858f324b4e3c994bb86c39c95954ade189c9f293c516c6e64af0d28f0f91d9c5678b33250d3e3516cfc1b94a8fa4c69b83b2c1d61b61b4f8752d18e2b175c6a93c1738e372a656349db915838dd389dc8d65c64b4e79154ae570c7656cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_1 : T1 0x358c51e8f146 ∧ T1 0x6ec58c51e8f146 :=
  ⟨ck 21 0x14cb296630ee31af0e398c793919cc6f1a0eda4f078d9c8e5364c58cf1b8d926333c7c9594b8ca3965c998d59791718f23d634a69935c316783b2f39326238f3a3e2d2995b1a52dc697199a6662727e3344e46ceca6c66a348e6c9fc8e3663634e4b64d91d0f1a698e55946cb873c5927e4c36c8e5595c639c5e1367169570f169f261ab64d9162e1b0fb265ae463c3978c72af2a8cb1b9632e325b1bc91b9a31b0f87469e518f14e792cd4cab2f18b633627388d71a6b8b2a74ab178b28e58cd869dc728f84f29cf, ck 12 0x3cad29c394ae29cb27c626378d459729c697964999f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_2 : T1 0x4ec58c51e8f146 ∧ T1 0x362451e8f146 :=
  ⟨ck 18 0x148dcc31d2cb9c6571963538d0f89bc986d8c6b1a278de5494e670e3632bf1a8aac6e31565f1a92cb9532ae4c70eca33e45b2a72a91e49d86c6a7c6561a3e1f90d71af2634e34ce51cb19786ca7452e4d2ace345bc938e4dc2e933946f89667199332b945cbc369361c9b0ef195652c96c7385e51678d51f8d32949b8e34bc515d1cab62cc9e2cf89743b2723a633b138df0e354718ce395e528de1d299c395cc98d2cf8b53161d91dc368b1b972631b17934c70e9367946c67e4c5ca666c4e955651ca7874f9332b0db0e1b83eca3362e36379458d9712e336334c39f194aca9e39358bc3a35935a1767247272a6e33947364ccabf, ck 18 0x398639cb646d1e197952b29e2c6c54e2e4773c932a5c966c59b8cd31b2a791a663c9b0db195b1b9342d8732e3ca4ac6fc61e2e4763517258d3999531a7638c6cb37933327496278e3c8db2170ee7236f0b91c53c1e6e161cb1f33932cc3e2671931bb2ca8cb1b3a4f12e4cf875271bc8c6387c59c9e1cc39a5e52b271386e4b2ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_3 : T1 0xd7ae462451e8f146 ∧ T1 0x97ae462451e8f146 :=
  ⟨ck 17 0x395c3cc692b0ce8dd8ac69f246ce2c2dae1b0e9729b8571b2a4d33e352397c3913e0f31b267c4ace8cd1ad8e534933b0db8c93995c8dc394e595e5322b4b8cf2a4f0d1ab9ca1d92c99cc5b8df258cce0f1da474d7, ck 20 0x12a3692ec4e5a8678c8f1c3b14e879f078d329a646f1c53978c64f2a59c6353971bc50e3e4727931c2796278d5899ccbc65963646f23626e54ad395239770ee331398e2bca8d29c798726cc6b9c8b3b85c1e34e26e18de32a7c6434f2473c6e53ca5b8638f03b0dee2b1b2a5338c9aec34cb643b1cbca8d934e274ae7c61ce1e4d85c5e0ed0ce5c63c8e2d2a8f9653e54c8bca2e1dc8e1ccc9e34793c55947c92e3392c6c719bc328de13be28f312b171e15b2ce16c4b7784b9728bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_4 : T1 0xd48e462451e8f146 ∧ T1 0x1a5148e462451e8f146 :=
  ⟨ck 18 0x17246e7293b1a593560ee5c2d64c2e7ca2d3919b0dce34c1fc21de4b34657252f13e133ca83f28acf8c992cce4f27c31e35496b83a74c5a96538d9ca3639e322e7217ca2d919c792d29a3e2de315c6331ae37318e3391c9e265c4e5c6647f0c9c39e331b94e34fc52b626790cdb264d978aca3c4b94a730df8d31398d9c1e8c9d83d1e2c6f94a3c61972f287394cb955c3b3ca90db45978cc63c64e31e2c6bc6a4c9c39e4d2b645cf18ee51cc69e531a594ec651e8ccaf06c6e4e5f, ck 17 0x382f389f238d2e338d59529c35cb83953635c585b17f2b26265e078ade53c664ac9c2f87194e3a4e52f24b971c56598c6de17073c962ce39552967195fca0fa251b4f199c55ae4a38c6d3c999c3b8718dc3958de1cac5d270d1e53166e47c30f399932c73c2578c78ae4cc6ca9b94cb2e465bc663162f2e4cc63acb92cf81bd0e70e615c65f21c9e1dc865e15df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_5 : T1 0x6558225148e462451e8f146 ∧ T1 0x4558225148e462451e8f146 :=
  ⟨ck 17 0x3a62393d21ea3f16332396578c4f07c8d93278e31a73718e37c4e8cc3a3593e2ccca5ca6724de53865ce2371ac37654c3989f139c339f18b4cca2f19e31c657878cc8cae2770ce719565782ce712acef287629e47872b2637394c5b1a5c969339578c3b61ca9a33c6e30e3c98d3931cf7, ck 20 0xacc96467c68d8d658cc6cb92b8f05da2c58dc78729b929b2bca65361acccb63199ce530f1e331c6633f0b4e333c9a551957947199e0ec3e4d31dc1b9631ae54b88f327259c39565e49d946c46c9a761cca7633295f16a61e4e4cf83a267c38e61a963c5dc91b8d8f269993b89ac66716791b18d94f263658371adc98d8ce60ec678afc8e325e43d9526e53278ca92dc32ecb873626cc6c658af2539a34c5dc2ea58cba4a4b3cf923c38d64a9dc30be17b02f86eb8c3c2e2f14c71b979471a3a772591cc3b391c1b9372794a8f2b632c8f4363718d0ec6f29519ce473c9a0e9527cf91d499c2d634c6f870f067b246bc9c6356947989cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_6 : T1 0x28225148e462451e8f146 ∧ T1 0x1bd5629846 :=
  ⟨ck 22 0xa164f631b946353c9c4cba38c67791b199718a79c36a16f872655347613c7c6599559633e2b32c2e4c5b97297847d2b2ca5643d65e19c3d2b21bb91b52a59971a8c7871ca6978cd0f4664db28e2a5cf198e79278c5663c8df198e1e46d471b8ca4f0f1b03b98cf952c6b454e6cc4e59c58cbc99564dc567945c665732a7c43e2cacc36ca9c46f8ac5877292d9c8e679472f1a4b315e49e33198bcaaf0ce4e54b0ec63791b246dcc3bf, ck 16 0xc8dd0d6656560ef1999935629c79546ae2d1ab932acca3c9c2e68d9e4c3a54f2658d4f94c5b34ca61fc3515e51e631a7332368ad93e519ac96d2b9469c68fc1cd8c77⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_7 : T1 0x3323d5629846 ∧ T1 0x714323d5629846 :=
  ⟨ck 18 0x47c1d31ad85f286e48dce47729517a32b0ccf8f29899764acd869c6725af0e92b64b8a51aeca579170f87ca32e4ae8c1a732e90e7c4e3266f926ca71a0ddc68f89670e5c4b9c9ac4f919f, ck 19 0x14c6567272654b51ac6731a53e29b19c6972963e45c672b87718782f11e3b6312cf8c5cc561ce3e4ad1c46f1397c1e61e271b93c94572a7159565793548cecc627e4d165c72783677⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_8 : T1 0x514323d5629846 ∧ T1 0x378af1629846 :=
  ⟨ck 19 0xcca38f0a71a3c98e9e44df299531c34cbe4d5c3688b9d89cf2942d8cdce43972e46d24e578d2a2f154f9343672b2a158f9c99592e34bc9177c58b466b951e48f0f164e2f931e33333383598ae71a64cb8b5e511e54e51f8d1cc98e398d0f39293b0f629cf1933a4c65c9b8b28ef215739365165963e5ca46d8b31c3be472acb14e358dca49cae474d874bca4c6e34f291f90f46c65c654d93338e3463dc5986e236cc78b318be4f298e4c6d95266b94d86cc595a7e43c9718b2ec5169c6e4d3f, ck 17 0xa99d264e574a34c6b952af285b2d9346f0ba1dc585b91cac63f18d2a51d1ae5c592ce5e2cc1e4f1a5786b318df0c783a5e4ae172c719f28d2a72372978cb4acc679331b13a3726f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_9 : T1 0x69078af1629846 ∧ T1 0xd009078af1629846 :=
  ⟨ck 18 0x1b4cc66645b3c934ccb949673926726c6f1a62d0e371ac978ccb1c399e31f1938d32c9e333ca394b386c72e51c7c9651cb8d5320f49e78b18f2a4f9438cf1a8b9370be319c6bc38b1c786d8b0dca9a5e546c4e663c7256c64be4c65c38ef1a1761e46c729678b1c365c78c72aa97c598ccb18d8dca9c58a7c666363e46c3994e723e471b265939c3933f, ck 13 0x32ad2c35954b386c9d21df21e50f271e1accb1f1593391b385bc8e8c71cb8d84cf2719e351ac6c3af⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_10 : T1 0x1b41009078af1629846 ∧ T1 0x360341009078af1629846 :=
  ⟨ck 18 0x19ccb24b652f2991d3ca65929c8f1a38f16646f1a578b4a6a5b2b2e552367c1c6a66339c2e351f92730e68b7238e594933f25998cf8c4e99545f29c46f86d4ac96f233655463e2cb87461d9783c3e4a5b07cbc6a8ce5632971ae47871c68de49b42dca8b387e329f, ck 15 0xc70e5c347c665c13b92d87ca0bcac8ce4f871b8c339e2d1c2e728d8e71372698d395f2a362b6324e7385b472c67268d7865cb197c8b956265c37199c9723938f9461f19939578d0ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_11 : T1 0x70060341009078af1629846 ∧ T1 0x50060341009078af1629846 :=
  ⟨ck 18 0xcc570d88dd2399e33c6a9c5947a1c72c65a9579323e524f2af0e4a6738ad2c6c6e1c9ab1a51dcc4e649f23e4d521f2658cf0e9f239623791791ca5e33299c6698dc6c65e4cf269364ca6729b83cb8c672aa95725393e5471933393c691e78b51730b63c3971a6678ac5d239964b8d333932e332cdc696353c98d519e33297ca8ce364f1a0f33f2a30de2d64cd8ab2e3286f1999c69ca9a790de4ca71cae2d19b1c52ce6572a4b346cce4b633e52993c8cceca8ec725f, ck 17 0x4963c4f0b3924f63343f294caae4d92c3c53963cf185d2e319bc36627613d463e1c3ce50d9d238d9c9958dc798b4a26dac542f3c5a4cf8c64f2998ce56c65c9a52979c87a34b8b3c697c4d93387394572c8db61c574364b933a46f266e3139971671ca964c7391f8cc59b0ad9633c6a52b38749e5371a918f9349c65678cb0f272c6a6f1a94e19c8ec5b0ae593e470de532b2c65c69c66572be272972b16b25c99472999e5707594ae8c8f1b2ca63e4ac65d15a35e25671958ce33cf1936633f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_12 : T1 0x7015b2f1629846 ∧ T1 0xd01015b2f1629846 :=
  ⟨ck 19 0x2ab231cf170bb21b4e594f1656530ecb85c73278cac6b1ae34c68ce52b73c53992cb8c6c9d92728b726c9d86c953c6ac562db8c9b2b631707cbca2cd61a6d18ee272c6b87919696ca59e2745a5cac3a4b29df1a94c718dcae1cac1b6794338abce4c8b78f13389cab8a78b21f26953637897286ce34e571958ce78729c4f1955c564e552b3e1b2c3caac8d9c694ce3473e5164ce34f12ce370d94f951cc1cae70d1e43d97934a5af26630f25e32333c3a4bf, ck 20 0x14d1b0e9cb2a35958e5517c5632bb251c6e4cd1a1f1f2698ad469c663e52dc519e4b874b8734c9ad8abca4c78b30d9d23661e52cf8d1627c722d9c5653e3461b33d3c2d99639365364d32a71a2d997254a67392b65c5952d2ec6c962d8b95e29ca65c68e29b2f2558af8a4d98f2c4e5929cece30b747194e5cf26470ee932d8d23636cab9318ece51b6467199711bae51b15b23998f1f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_13 : T1 0x1b4101015b2f1629846 ∧ T1 0x134101015b2f1629846 :=
  ⟨ck 18 0x572a71a3c98caf19a1b9524f18f3c1d6664cb9313c5e31cc66ca27c6b28ae51f84aecb194e631e7c654e31a6cb92d2f1658e4733194f9497328e64be50eb0f1a559947e4a72c9c594e71655ca54e5f245cd8c6e19c70db8d2726711b6571945be4b166ca68bc95a5caa3932f199633989c9f87519e546b1c3971a39332f0e32e4cb9f22cab29cc69978b269e32d18b5b1ca8b9b268796589cac33de49c39b2b90dc35ac6f, ck 19 0xcc1da9caa58d1dc5338cc7878ad32e29c3f25b16159c58dc95797139694caa78c99933e1999ca363748d389caf2b8d1c9b0ae35c94ce3529e3c638b3979193b266762c7248df1a354b8b438cf1a3f0d29e370e7c8e4788ee31715b0b9c34ee4d1e43d259b0c7986b6c8bb2794d331998d9543b952761cf2a6364f1a83cca4ec7258ee37ca4b398d16cc8f8cc4e1d8f238c673c956595c4b8ce8b3e533257168e7156895d878a7e4cc31d2e1f0c79659a2c8dfcaaa54792c8f29959c6594e331b8c637c9e31ac566c7945c1f1a39c4e65638cf8ccb26b194b9c4e1c94d668bc567c6a2e326b8c965367f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_14 : T1 0x6ec5b2f1629846 ∧ T1 0xd90ec5b2f1629846 :=
  ⟨ck 17 0x1ccb256a5c9c392f28e4973863cc9b1726e5723638c596e4b4997293e2c6cb23c98d63347c8c7653b0d61b9e532a5c999c69f23958e588ab63b09d89973978d1e4c66632f258d5934cbc545971a7873f1993a354727263964f928d3c538f129e6364af8c7194f0b1b8c7f, ck 18 0x2ac9c5959c58d82f394386d72f198d4a639e4cb2aa29df2569265764665c64c9e2dc397c9986738d0ec634dcb8d2b8d2538c7c666e334c5ca33b238c73e52b2ca938d9ca4cae4d3c6379466537198ca5b9c1ee4c71654e59c4b35394b7168b370793c6962b629d1a739f18d98e1e48d9e314e17ca55a32f86595c6578cb298bc19f8b1b19a35cc572a36670ea35ca58ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_15 : T1 0x1bc990ec5b2f1629846 ∧ T1 0x13c990ec5b2f1629846 :=
  ⟨ck 18 0xcad164e1f16649ccf28d9c3a58c71a7930e9c64f29b8730e72b16b0af8d271725965f1872e1173cd9543b2b3925738b8c6ca659ca4ca3ed2af168d8c6b2c8e726c7950e9c5cb8c6ce31c99932b937193e1d4a8f139ac399c34749b8f28ce5468d9fca8cad1e4694f0ba1de35468f19c65c6986d31f9468e32f259942fe48dc999c572f, ck 19 0x3326a35a53718b394af16658cca8d7236c364e1f952b09f38b524ee28f0bc7316a37198b938b5c3c9378b43ca39728e466e2b4e6334b0dac8e1e8d8f8d52728fc31764c98d2de552df131e362c39ca965e51aaca9936626e2b19d86f29998bc3195ae25c56e4b1ccf932665c707589764de2c56712e8f0c3e95570da9392bc69712d95631d8b318e2b932be1e1a7239672f1a1b595268ece563172d2ae1d319b2be5330ae5cca651c8d72b325bc68f1a85e64e272e26d3269bc6690f659562b29d29e4b298f27e5349ca39918de4ae319c5a3cc6f2199f0659c63e52e5715a662b392b2ac9e46cca563e2c7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_16 : T1 0x34ab05609846 ∧ T1 0x24ab05609846 :=
  ⟨ck 18 0x50ba954bc4d998d436f2a6549e62b62cc6b0d8f91d2649cbc1fca4d9a635992731b2966cc6738ccc63b44ee3238d971b166c3e458d31ae178dc566559571962e564d4f8cd4a7264bd0ce7079395caa1b632b9728e7c61e938b176316a2d3c5b9167258f8729c738c7470c673c58d9e1c70f438e561eca54f1538d51dc2e36346b8e2e532cbf260f0dca1aa7ca61d933e54c9cc3565e51371b1a8d9e4c99c6672631bf, ck 18 0xf235c93866c36e351c6ab2f31383d48dc62f19e2671b18e3596278fc34d1b1671696651b8f947168f307a532be18d3946f18d7147f1a352e2d4b8972996560f49dc339496f943ca36570f8ab46636c96934f22cd2a9e2f877164c66679472372362b3ca95e532718d9789c6c36387c0ba5c7c8d8c71b390f899c66f9472a6b15b162dbca1e338b619672c9c58d8c6f927268e7263c6a2bb1664b4f0d8cf83cc9a7271a8ce706da5934f8b34c4e4a77264b94ce5cca2ce53f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_17 : T1 0x6a57e305609846 ∧ T1 0xe08a57e305609846 :=
  ⟨ck 17 0x106e2537385d3c8cb1e2c8b7259ca72316e359e1c970ee2cc66c4e3392b3d0e718e8cf932725cac98cf29597c3629e1ca37949e4749b385d28f0da35371652767c4cd931e655259ca5791b0f22b964ccad38f178387c9a370ef, ck 19 0x65d1871b27c369c8ce3c63b258e46eca9994cb1ae3318de5571a564b46f0d65969331cce531cb4f0e878748f133978cb8d94a8fc32d0f2365c5b0f956334b90b9c55aca947399495f1a726a2fc6338d38c6e34b1e4b30cf88d8e3e4d1d8c71c9932af0b89fc0de3664e19c5e46565f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_18 : T1 0xa08a57e305609846 ∧ T1 0xd7ae87e305609846 :=
  ⟨ck 17 0x127165731aa91ce33c1b43e55724e4c3a372c9e31d4c985c4fc9b165e51ac9b8729c6a34e72275952d929bc3965457867587c6a6591cfc56938794d237945ca78d131b9ca8b61d869964d5f90dcc70dc3946e4d8b593f0b634d952b2938d8f18e33ca3e1c5b28e8d64c6c6ca6e53943b3c9a30b637394c6c7e1b2c1cf0cd6517c53a95c33939f28b0f4979360f16721e7163c3a50f8acc6c6ce467c6538b525f919d2558d61cf260f6872e2bc68cb8727e48ba50e8e5f14ae8d1c2b93cbf, ck 16 0x14672718b879371951e1cb8656719c94b9537892cbc729338cfc998ad0e76526c5b8d1f263872536e515538de4d394ab272658ccb8c5b3e28ec3f13946e342ce89dc59c5995f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_19 : T1 0x1af97ae87e305609846 ∧ T1 0x12f97ae87e305609846 :=
  ⟨ck 16 0x460cf1f30d85a7634672e0ae3c1df0acb892de50d91d95ca67298d9f189e349c569ca35c657caa539255a1f433a5879378c72c5a63c3ae5139c99c67318ace3726c958be4719356c3f, ck 18 0x32671a3c58c78dc64d8cce29e513d1b8c54f0e558b70d94cc364ff146794e4958f89b0f28d2e25e3271b1f2389d87958712f1b42fe2a9b1c98b4c671b8ce4cc73c368e35e1b30b3c9a1e1b2e3c6a70e4b3b865c70d8d269727952b33c996724d29e728e35a15a729e2e5f26a631726c98b3391a9b3c8f199e53327199c5a478d4b970e5538c6de46cb1636516f128e38e8bf26635953954e4a959cc7e31ca57245e654f291e546e46e32c9f16c63938a78e2d2b93c34e5a54e1b638746e34a9c6cd3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_20 : T1 0x1a54b8e87e305609846 ∧ T1 0x348254b8e87e305609846 :=
  ⟨ck 15 0x72b4a72a17329e644dc6578745b4b23f0e64e1b2b8c36c5971e265c370bc66e528d8abc563ca537c98b931c5e51b19c9b13664f934ce532ca9395a3719b0e3726f0d9984f1a3b19728ad99e5199b8d491eb254e5c8e5e474b231ae367318e3472b2c79f, ck 17 0xacc5aca4f3291cd18e62f38b392789c95b2398df1a59338d6552d941bca8d8f0c78ad1fc634d86da31e9299c6a378c39c5a4cb1e394733c63655e471705d98cf0f8c6cca362cbf196872b2539c790ec5ce3313ca59f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_21 : T1 0x68e48254b8e87e305609846 ∧ T1 0x48e48254b8e87e305609846 :=
  ⟨ck 18 0x14b0cb8e329cf19392e51b3ca1cb9247ce52cf26a52c6e532678cd363324e692b9c8e31e3b87472acbc45d8d6386b4698b70e9ce4726c6c69c66e4c9b2b0b99f2561b85cc8f1b94e34587b2c6e51c718dc98d48e69578de44eb2633634a2f0e53f871aca38da2cbc538c78d1bc664b9332e2ec3e49971a9c34f18b0ee3f23a60f14de4d2ce539239cb24e79315c97266e7119cb19794c39e4a66377, ck 18 0x1b21cbc596562b8f21c6a3e26ce18f34727264e1b4bf15958b54e34b4e2c96ce5331ac38c3ee4ab2a3c2dae4d2c2f326516e678cc95a70d93723b1a364d3a652cf8726c6598cdc33a664cbc6964ce33c995938c71a639e4d27f0e1e3589cab94b2c8ec3b2a59c4e6474e51af92725278f0ce718d8f2c3a68f8c6637199c594b39c782d1b9c7173286ce8cdc62dc9a59a549e2767895c6ca5c8e5961bc999985cae4cdca59654b4e4d331e5273ca68d61d38d5c69364ccb8cb3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_22 : T1 0x38ac40b8e87e305609846 ∧ T1 0x6948ac40b8e87e305609846 :=
  ⟨ck 19 0x52d2b2b4a2e25c78c56e31bc6692b61b4ae5c1a6671ae4e2c39c636e466c7c318f18af93c98e386cf19591cb296394bc72e352721b6631be52724e53e4ac5b32b127991dc65589dc62c9fca86d89791d50f256629e6347e26b2ac9d1591d1b61f90e62e51cb3c64ec8d2672f8accc59c1cb9473ca53958ce31e4a9dcaa395956331b7265396e4b4365c65c98fc658e658d329c7955931ccb2a65e3287b2b89d299c6a5398e714f0cd92b5c995f, ck 19 0x1b17298f2a358e3394cc7863a746359f1a364e553273874d2c5cace1d170cde331c96595ca994d6378ca5b49966cab8cd1b2a59c6ca62cfc8c67a5964d871b8764b17326791cc9f1938c9e346c6971a4f8716d649b32e4ca7925a3c670d87e1ccca6713572536362f256393f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_23 : T1 0xe08948ac40b8e87e305609846 ∧ T1 0x1ad208948ac40b8e87e305609846 :=
  ⟨ck 18 0x132cc68b6c998bc691e4e46d994b1f14e4b2e478b1b994395933cae332718f1d83cb2cc5663724e4b39571a57919a572ab169a5728ae4dc95f0ae39313979265c657923b326b8d26d7265a4d0b6a3e46b2654f23b1e172c6b0ee4a72f258e331e546371c79392cd86c3c9370ce3e1c8dca337c6946c8f94ae19cb8732c4e4f0e2de2b1998af0e86f92d0b863dc179c3664e785a3c66f, ck 14 0x15c2e2771c3478b64bc590ece351b29c9f16a2c3e532a7316997871b48f163c4dbca62e38672a2f1b8376316d2652cf3ca31e34b8b271638b3c66938cdf2394ca792cb634ac64791de58c97291e33c6638de1689f17198c762f0d27978b25638bca5970c71e9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_24 : T1 0x12d208948ac40b8e87e305609846 ∧ T1 0xcaa8f92440b8e87e305609846 :=
  ⟨ck 18 0x2a8726e4ce4e3518ec5ca2f872691b71a578b23e1d25964e2b3ca48dc4fa5c4e2e2b36338c72bc68c57868f9517e4b31ac35b1ac31b8cb278c72a6cbc968d9c8ae5986e31b4a8db9625de496572965164f1f11ca78e46c70ef131b2c9e5635f1929c9b952e246d95c692b78b2359c1e78d1d31b1a78d44e8d729c6392a5c6f28e533b8b25ac7264f13645ca7c35b2522f86cb8c6dc4b871b871be54a962cd64af296664957178caae3318dde2c658dc315c3e2bc4ba6f, ck 17 0xc8db1b28e70e52e4caf16a6634cd1b960f934a95cb870e7c3658d26cb8cb2671b87531abc6994c6b871b869c36e4d4b27169c8df2aa5636594c9c39f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_25 : T1 0x1c60aa8f92440b8e87e305609846 ∧ T1 0x1460aa8f92440b8e87e305609846 :=
  ⟨ck 16 0x3133c92d392cb99272791e49f19644dcae651ccf263590dca79372a4d8d39349f, ck 21 0x12b2caa72718d8d62d0db833995c3661ace5c9c51ac69e32c6e32bc29c36c5ae5477952a738752c9916c78d2f1a34e38af16954cb9c8d938f83c8db16f06a64f1a54bc3b9471e5159e459938d32ce57196b951538cc7c6668717652a7c86ce5e2b266c96c98f16a652e347c6a565c56939e0d8da9c1d994ec6a29d950dec538df2394e84d1e19cb9ca326c67c65664a78ce331cbca61d939e2725714f2663c6930f8d156f25aa5629e31b786c5478e4c670ef1439f293a478b70e3651e2d2de2b4657c58aa937161b338cdcb949e3432ce2e4dc995964c798ab2be131e1f2c38e54c6e558b1ec6466b385b8ade27319c5a72f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_26 : T1 0xd448f92440b8e87e305609846 ∧ T1 0x1ad9448f92440b8e87e305609846 :=
  ⟨ck 18 0x1971b0dcb24da5a8e41f83ce471b1a536519cf1a3f22cb8ad19e325ce32cb726386b8c5ce196d2e332a4df21e2cda3166762cce4dc9838de33932791c789cb7, ck 17 0x32d24b89794c8ee28da371e326cbc96633646e35948abce4ca68cf1f253a0f0f8c2bca3e4c8d9c697938cc653970dcbc35a4ac3a72a96792b2a999729b8cc998b3c9c9b8721cadf19360f4ae4c95e29ca3ca67c643e61d265e62b1a51bc6ca78d43c4e3e23ca7172f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_27 : T1 0x12d9448f92440b8e87e305609846 ∧ T1 0xe723492440b8e87e305609846 :=
  ⟨ck 18 0x554a4cd61e5994ccf21d8763538b72998d72a9972692a6e47849cf64671691f073278b3e1b1a17971a98e78732997318e72959634d9363477c273959547944f93232f90e6b29c98dca4e3a392f1664c99be32594a71b971651f295970db264cfc3965625e4b2caa72e3619936632f946ca72631bc9946f0667276538c97e45b2cb271964a7c4c78d6334f16658e358b47e545b2ca9ca91d99c6992d94b8b2ce2acb1bc8e591b2b654aacb91d3ca9338b3632caf94cb1b19a5389d2f0b8f14ae53c8b6435c3791bf, ck 19 0x4cc371a5c36592bc4ad8dcc5a5ca31e94a766589a3ca9b94b6362c567295b2ca3653877c46e54d92a5cc9699e2cd295ce1c9a762d22b949b655c6ae1c6b4a9c72a6a7231e38d53f0e658ce272b1e59199d2b899b1c395ca587e544dc65c66947c671994f93471ca395c9c6a664dc9996558b83ca7f246b8ba4b2ae552a372a61f8c9c995794c695c9a5e17491e256e53c678ca36730d8e4f195a4cd8b1b633e4a8e558999f0e5c6721b619f854dcaa967c389b32b89cd0cb61e787170e6c6794638d4b2dc9a27c62e3c399e5331c5671995c8df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_28 : T1 0x1d32723492440b8e87e305609846 ∧ T1 0x1532723492440b8e87e305609846 :=
  ⟨ck 18 0x30f09dc8e972632e2d31e5532e2d8cc6c5b1655e1963654e31bc367299e2968e2d1dc9879637ca963358d2c558d38f05f19c39f2543a971e334371a3e461cf1a3971359f2398734b934ac5c99789a72c652d9578ca6533b0e93633e2d0e476f294e329cb8c8ecc8f256c68738ab947c9b11e4f855c5a3c946ec59e31b2639c98e71a695c692ee54665c36394f298d4e46f24e2ce4732f189cb654c4e72b92ca71b919d3f, ck 21 0x1a6c68ce5c723872b3933c998d2b29656e534953b16cb94c731678ce32b0ced23a4b7c38d8d617139e3332e172e4c99e51cb0a6cb318f934673c65c4b393c616e38d3e0ed2b269c6c5a4d7198d8d5f15386e2c6c5978ccae54a716c991b995c591cf1b8b4ac721b3c4dc939792b47163ca5c8e53562f25a8d64c73f1817d93278670e6e32a4f318c7394f8994af29c36658fc9a1578a8f0e3e0d3e1e2c5ce471672719654f94d438b6728db189f2951971e53f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_29 : T1 0x43492440b8e87e305609846 ∧ T1 0x6a348af1609846 :=
  ⟨ck 20 0x134b271c6a33231f19790d93a277193caf0e32d8a8ec632be51ae13b1a46d965723663654e3645b8df168c3c4b6947e1d30e553873f287314e686ccae378a1e5c3aa2bc9a0f3f152ccb1d959659529ac5b1c665638cf8c9c6c6ca8f2a63639ca938b64c675e52c7187c558b38f2a1e4b92cd8adc9a3643792b3e31ca6ca5a4b2b1b8725f25aa4cc6f232ce355b2a5a51b8ce4a9f9263cc6651f0ce59ca4a4e794e1732b8cf268bc98e2ace4ce7ca478e32e3532c99e4b458dcca358d964a59c7c9873e466c394ee4c8ee5352ca9c71a4e4ce7162af0ef, ck 19 0xa3a4cf0b33393c92d91b271a78cf158b1e4ae4c694f1f23946c36738ca6c69ac68db2a58cf86b1b1a961cf2721ae1e4cbc3a363794b22af338c38cf2971a3f2a5879936524ec6a791ace54e2d1970cf8d18d87c5999b2a5636634f0d94e6e334b18cf1939f1398d2a36c2e3960dcf92a5cb8c9ce4a53c3a633338d4a6f0ce5714e4fc9a2d96365539471ac3696e2cc993951e378d316564cf2371e318dd2337c3259e4d93394c66c994792b99579335266c5634e53f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_30 : T1 0x4a348af1609846 ∧ T1 0xd02f048af1609846 :=
  ⟨ck 18 0xf65587951ab3266e46c8ec58fc346e2cb92718ab653ca6728ce5595952b2be4ac714e67231e4b78d331c99c538e332e534e5637266a5c69319e53338ccc79546b7c9a94b38c6e5329b26c6a59572661dc6678d2acc718ce1d8dc3a8b659e334cc658b965ca9595c5652cb99e31c8d7234e971939ca631ca5cb98731e4c6a726cbc658cb18bcfc332b94a5e2d32a4e721e5c6627c549b8673e4cb255991b391b33c99972a8cb78a72ca32ec2b93c389f18d5f, ck 15 0xd0f2a9c8e33c9993931b98d328b38dd2abca876519b897c6398e589ce55359ca4e30dc9b9392f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_31 : T1 0x902f048af1609846 ∧ T1 0x1aa500f048af1609846 :=
  ⟨ck 21 0x34b2a5c699689d19c3ca9b19e4734a9ca73946c56637383929be5467474726698f15c6a398e331e70e86f294b998cb8d46e46c72f9553289b724b8f18789e3c694e3295e31c3f874719ca8e571964c672bc65f1a8d58b1b24cb9c6561d874bca4e34c7e1b0ec47899e79166b253965c91dbc8cce558c59e359586971c39e18dc5ce2cc2e3c992e56e46592dca396c639394cf16399e5499695ca6364e2e4c9e51c9f255634cc729d916cf28b1b93e1571acb268d5f199941b8eca572964de547234f14c7933935c963587394de33158acf298e33372b85a3c5c53594b1ec935319e31e53ca61b18f1636c69c5a9e4cbf, ck 16 0x469c6653d15b18792d265b94e1d19ce0f2c7c68e353c8b8ce32c93c6a932d8747e5725a6558ad1ce32b2a56561b2f8c70d8d9e54f268d43b26c699e3352a719e15b42f19bc641e3c9a951b654f86a8f0cdb9529c985f9544b9d7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_32 : T1 0x3512a500f048af1609846 ∧ T1 0x2512a500f048af1609846 :=
  ⟨ck 18 0x72b28f1ca6a5c98e8b1ce1cb91b19e533c1ce1ce52e52e5271b94a36467971ac6ae486ce5c638d67c699076cca57923e19b48e7292f949b4372ac662d8d9cc78c5cc693cc9726c1fc8e664cb2aa7951e2cb2c58f1cb8c72a6c932b8d65e471794b2f1a1cb49b8cb15d8a747166ca86dc9964d8d5877955268caf19399331f9472726e3532965c6c64f278876b2729c276a4d39f, ck 18 0x16c972995ca49cb8c9dc3a4b92c71b8cb328f2a6395c98e47e528bb16bc2c793591b1c92ec3a72638de0f138bc66664fc349c2f21f836cac6671693f18d8c5e2cba4e53454f1a719c68d4c5a4de37166343ac6c98ce78c716dc68b694a8e4f1729e32a99cf134e2d4d8d15e4731b7934671a7ca39329d9896c9e529c9a3694cec694b16e33b23946c7e5307b26279316f18e594b2e31a9e3472a4e7933e2c2e5c715a52b8ce329e33f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_33 : T1 0x1b4100f048af1609846 ∧ T1 0x36034100f048af1609846 :=
  ⟨ck 20 0x11a3cb1b164e27c666654e0e3ca5657236e19ac569c64b978cb3198d4bf10d7634e52b951cae4b1b172c6b2358b9589b78cd13c6693331a64e9c62b63b72646e631be31cc5cbc1b360f868dc549b3ca33b8c1da0e749b2e1cb64d72634e5338a5cc6e46de5459d1694b90b7c98c26f8dc6687437f2a62c5b8a76295c964f13e323738e1730d94ab71695265a7c5659c39ae4658cf268b651b952b27e5344f0e9c956973c3965172599ca4d7168e592a7945be3324f1278f19392e4c726b92b718cb8e32f8ac3c5a51bf, ck 17 0x12ca94bc98e36329c678c9c72595e524dd2c38de1d4d3295f0b1ce34b86c6e2b4a732f194e589e44bae34abc66a51c3e4a794996b1b326c64d6607e352acaf0e963514f266c953e5171a56f83c6715c9b2637155a1b5c6939364ac9b726a7c2d87664a5d38729e2726e1c7318f8cad9472b19c965c6962e3c93958c71d97238e4d8d9465d94cd1cb92cccb2fc45e5139b169e4cc671a59c6794c9ccc6a2ce352e393e1c6c64b635c5689bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_34 : T1 0xd12506034100f048af1609846 ∧ T1 0x912506034100f048af1609846 :=
  ⟨ck 18 0x54a4738e32f168ad1b946f162d817b28f38ca7327c661e2e552c5c965f2634a69e52b319e5ca332c7073e34723c2d8e578b329b19c8f0e9478b1f931c9a653f1a9471a998f8959c725b18cb9c9993c8e78c55d29ac6978c86cf19991767c94566e1b32b1a4f89cc5669934f8c3b1b26af, ck 19 0x30cf29529e1ae5586cae1b12e61b2cab1e195cf2363f0e60f319e34ac655c550ee358c7c4b399331b31a938d962f85cce4cd4599539c6f92672a367c9338c8c71b99ca636e34ac699d17948d925cb33c2ee2495e32c37ca6469e3327ca8ce5f13511c5e2b8cf1a4d1c39c5eca6470e7a5561c733e5474946e38d9563718e4e729a9632f85c7233a3955073f0e4f11e46793953f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_35 : T1 0x1c44c0506034100f048af1609846 ∧ T1 0x380444c0506034100f048af1609846 :=
  ⟨ck 17 0x133a54c5a59cf0e4679531f192b95364cbc934689f29e2b34cb94b43ce1c6c98f1ca8cdb0d8f8ac5a5f069e1b2790f38c7168f87c4da4d8748b385f1ab946728d71792b23d632c79327268d38acb31bc64e4d8f23a634b3c64c6d8ab37946d1ca39871cfc6a6365519d4a33b0bb952b2678d32a6f, ck 14 0x14ac8f292758d53915c5bc3a4d8ce48fc4da35651d94c734789cd26594dc3a7c34c5b06f163e46c971cae331728e4fca3931c378719f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_36 : T1 0x73080444c0506034100f048af1609846 ∧ T1 0x53080444c0506034100f048af1609846 :=
  ⟨ck 16 0x2b0eb16c51b45ae3265c6e53338cb327c98cace52b1c5b89cb48e39f0d558cc9cb92c6a9d929b321df28d2ca33cb89e4c98f17c993958b4b97, ck 19 0x6365636524d9cacc933e331739531d71a5992c8f91b328e716c696e52b1c571a4b9c07d94de15a4e71a38e556c5aaf294e34a9e327338659c56ce34a3b322f8dca669960b668de26c6667338cb1af25945195e5386f25c935958d9c4d9e2973329339c651f237944d6c4f1655f2564d949e2ce49cd83b51caa272d869d0fe1672a63c38ce4b70f16654dca58e1f264cd632b8a68bcaa8f316379334653c67e0f4b295a2cbca5363726338cd1b729389b1a77954672cc34e5c92bc9a6671a391d7166343e52b5e439c5b14d3a47c9961d19cc963e33c3399c64cd8d38df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_37 : T1 0x1900c0506034100f048af1609846 ∧ T1 0x1100c0506034100f048af1609846 :=
  ⟨ck 20 0xb54d2a365c8b64d95c1d31a6679994bc61ae5958770d1978bc3a4e9272c6a1bc691b272e3e332b165e1d2586d98abe3c663a469b991b4b4a4aec6788acaf1e31c9719634f16b2e31b7223e4e33256742e64d327f14e4d2e1b4ab3649c6a6e1cc398f2786b3318f25a4ce2ca7665c4e3b8b58c6b13c9962dca69b0d3986e2d167166e3349aca6e4ccf283b47e1c9c671a952b8dcc68d27632cb0f954cb2724f9332b1e2fcaa34b9916796332ac96c35a2d9597394e54ac987392c6ce473c91d978aaa70e35c278cce7138ce1d2e33c696332e2b27c9628dbf, ck 18 0x1b16c1e333388f898af11a679cbc952cb29ce32e58b8729c719ca59a64dc699336327637292e2b93f265326ce1b272664cf266654738ccce2b3c1cb9a19d94cb2bc638e61ccf8a396c3991c65bc34b38d2ca3acde22f1656d2993c62dc5a5c6471cb8b6549731a59f2638d1c78c7654ce32b8b29c6e236c8f2e34a8bca70dab94c6b3e0f2713c98d27963516e394733c4cb2379c34d691e483d65ce272c9f254678b0d5c9e4cccb3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_38 : T1 0x6a5642f1609846 ∧ T1 0x1add40a5642f1609846 :=
  ⟨ck 17 0x52d2a1da4d8f0e4b85c6e55c1d8d8cb64c6e4d874c53963c6a365392971f16565e26cc3a748d98d678ccc39cd15951738f0df164c678b8971c65ca9c69593259f8c5ac570b9f0a59c64f38c7545d94cc6ca38e1b23c7e49b28764cc997c39965e54aca9c9a3ca6c5ac661b61cbb870caf19329b939951cf28ce2b3157394e51d239f076653928f2fc0d9c664e58e379530e78ad543d8cc38d877951b49c36711ec6378c77, ck 18 0x44e38f0e7165c58e718a7439b323e31993ca347e485e71ca7929ca6bc64d26332e794b1e52b4999bc953a594cd2a5ca7932c786b4ab299f1a64b1763330db1b8c7139cab2f0d2674e1cb1c35b3958cac5b29ac92d9c4e3c8e2b8e3591cc6b2f93198f262e795346cc39c6e1a9c93d16c8b96578cca72a565c396349d93f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_39 : T1 0x12dd40a5642f1609846 ∧ T1 0x1a5140a5642f1609846 :=
  ⟨ck 18 0x46c2cb6331762cf0d632e1c8b398cf2b1a54d92cf94cca9c993979468e72c996c61b978d158e346f0e5593c5664adf1a3964d39951ca58f9319b94c3ac63997165c9a955e32aca63c9c68dc99e52b19958f259c68cfc83e0d970ee4c9a5c3393653658b45b58f298cb38cbc6a35b8d4a2d635933c3323539e1e2cf271a34cf8d0f06c6e33c996672f, ck 16 0x146c9c43ce8ce5671a1d193e079c8e3659e4c718ec5365f2a8aad8695b8a3d2b07697197c9a553919738d19972963e1962f8b29c8e64715fc8d2e48d7644ec96559727943c9c5ae32a4cf1a5993f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_40 : T1 0x34825140a5642f1609846 ∧ T1 0x69c4825140a5642f1609846 :=
  ⟨ck 18 0x71a727151e544e58cf11e67198be54d2b26c63c39c69a936538ccd8ca97c659472b9f268d0b72b9587329d943b328dca53793196e23d2c659ca6395e0e695c9729f07650f994ca789b28f2a4739e2ca5cb25c8e53395f0c8eb199e48e78695cb1a2e94f8d1728f26c6c935a347e49c64f2c338d8df, ck 21 0x14aca469d95a5316f299471b29e56275278ca637387433c969c9a3653e4ca4d971709cd978cd1ce51d23c8f0e58de1b26c9f0e476331e4e52c6c33a795544f8c72b272b1565f23a35269e3166c93724ce5e3258dca99e0f0f1f2958cc78b26e0b658672bc4e7932ac3395e318f158f292ce2df2a94e48cf164f2e34971c5b2b265960f9592fc5594a71998f28cbc3a9ca1d1b93e1b26c65cc98e0ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_41 : T1 0x49c4825140a5642f1609846 ∧ T1 0xddaa4642f1609846 :=
  ⟨ck 19 0x14712c1f955c4b4867e3328dc5346e33c65a9794b9472a4b71691b8e572a5e4c6570e70c786ca7c8d8b8d6387c5319e4ccb1a78727e4b2c8c6e70e1b31c8e3f23719532783b92c1e792d39527266ca7e4ab2aa7237168ce939719a4ac6b392d9253ce44f1d29a47c3b28e4e79498bc5c99f2651cc78d1b1c4e4f8c69cbe32c64bb18ae0dcf14764ac4fc34b83d8794c9ca26c9f931876c16e34c3bf168c9cc9a72965a316f8742f1a45ec58b1ee353c0f64e634678716c979344d3c5654e54c69f1a3664d6346c7e159c9ab1a962dc38c7c38e7863d15a4fc55653878d869c9a7945691bb2794cbf24e562e2b272674570d94f9331b15e17239b193a3f, ck 19 0x14b32721c638f8b9156570bbc3293b92c6c8be4c6c96e43871ce0ec7c94e38dc693970e4c78c3c9e5794c363cf1656317393263e3516ca6e323728af18d63e2636d0d8d8cc56e1b794c718f2a53c6693634f26649c6b8b1ca8fc5564e278c95f0e53396517f1433cc6971e4e1a7419c76c32cec9e28e568d864eb257386d31bc68d62e4f19916f838cf29c63591f2399564f863994dc59c69719c9b1938d1e4a67328f949c5c7c3a632b32b2c59e334b9271c6afc93951b98b0ee1c36c6c71ca2dc362f94a723ca78caca9b14e473f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_42 : T1 0x362be1daa4642f1609846 ∧ T1 0x6c662be1daa4642f1609846 :=
  ⟨ck 16 0x134960fca32b0f8c6ac363c678c98bf28e0f85d94b2a9cf24e4635e2c8f16c8f2f0cad0d8f8722e23be49a2dc658d2ce1f1699296c795166f91a9cd0f2867935f1a465d0e353e1f, ck 20 0x1131b92f1b23a1bca998b0e5cf2aa4ccae1e4e330dc8f233e461cab672c993ac658de079387372695c364b3e4d0f298b732a3715e312e392b4f2722cd9bc4ce4ce4cc379332a35c33a7899c3d23e26595c68f0db865733c3a1cb87266e18e59c9cc964e31e53e4a9e1b2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_43 : T1 0x4c662be1daa4642f1609846 ∧ T1 0x3733e1daa4642f1609846 :=
  ⟨ck 16 0x1cac6394669f3193c1e8578d349ac578ccb1caa4e31f18dca2e4c5be264d72333cae256b2327cc6a4e4b3f2a64c7238e794d265c655c2be2b493b1c6a499f1a86d8aac9917b1e45719f1269fc6655931b865c4e4cf8719c87b92964b729a53ce51b2970e78cc6729cb0b9570c5b8b3643e3431e33c639f1338d398792c99e49cbca698c6e471acc731ae2d78d319933c5651c996e53653c4e895b2a7a70e5f, ck 20 0x49b1478d9c5c9a724d4f2a1d19638be1c3ce1c98f26c3b949c4ea33c938f29994b1ef2638c71c72a792cae4c71ae2a989f32c93a47729e43cc3c698dc958e2dc94e57251e45e16b1f94c5a7265c6e19d34670b632ace4cb326cae1b2d7166331ec6391b19e3c61cb8c5ce2de1333cc5c95a0f6329f2a5c6393654b62aac5e4cc7163f1a5985c79333f263634659953c62d38e532f8748e9876372616c793c58d8d38cb493f2987319c6664f27931e1ccae2cfc353931ce4c99b3872c879c394ee495c33c6879789993c5c4ce71a339529c3e51b46c7619f92c731a956c2d3956c783c65ca67271938d2f23172e54e53713658dc338653e1b71968ca746bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_44 : T1 0x6fe733e1daa4642f1609846 ∧ T1 0x1b15e4fe733e1daa4642f1609846 :=
  ⟨ck 18 0x29c64bb19c96591b3c8d31c97168f8971c98cba36722b32e1fc98b459578c65c6559b265e32ccc8dc372a711ae34cac6bc52e361f264b1b8b4b94be5462b64e724d665239e9319f253a54fc1c96ca2dd85d92b8cd2726e34c62de1b163c338ac8f933c3698672cb8d934fc938e339499c929ecac98e1f18d794cc65665c9a7164d9e25d1cd191b8ee2cc939f1a43726a3e486d8b6537258cd92d9499f8c658f2e2b4c6c4cb653c99531f26387879f, ck 15 0x73093f287643f2a1e4e551926de0dbc5a5346ae4d265ce30e57c8d2e34c7c338d58af2a564c96ce5459c4e4cf23e51b165cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_45 : T1 0x35d315e4fe733e1daa4642f1609846 ∧ T1 0x25d315e4fe733e1daa4642f1609846 :=
  ⟨ck 17 0x19971a395cc9ac61b8ce0f58cbc56685c4f339349e1b3873c29c65b2b8d46c78f09d9273638b28cdcce0f29c6c35397943cc6a53cc7c91ccb28db2967926d0f1a56678793342dc5a5a5c65caf0e4e62e4cc671b91d929b29cc6a5b8671cca93971e319d29991f2652e97252b1b9566cab86c72a3472cbc6b22b8b64f22b8bf, ck 17 0x14c9a5399c564e1f329c6a55267a3323b4af28ea2cc9c7164dc965c995e5469586cc9f258ae1b2c78cb9529971bc64c637238f92c698d719e4b30e99724eb931b318ef238e363249e3fc56358ce3518e7933331b85c9e16cca7185b8ce4f1a962b2c57954738672de3349c6c8ce70e365946e3c594cf2a46c6e6658cb632ccbf198b1ce3391a71c679195713e3331b24e965659719959338b19e331e3c6554b8d33934f293959346f8cd271a7238d8f9468d1e3728e70d9338b7198d994df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_46 : T1 0x1c41e4fe733e1daa4642f1609846 ∧ T1 0x1441e4fe733e1daa4642f1609846 :=
  ⟨ck 14 0x32cc5a5953919e526cc652f85c633c4e91fca6562c3b86595f0d98786dc1d1b9549cc94e4ce63e4339c699f, ck 19 0x34c3a5c6a68dc85a79c962dca56932cca5ae55394cb198f27299c38e363391fc53a878ce18dcb8c6c9ac6b0ee4c6d4a3c5b19727ca98cd8ce4ca760d9c4db299b8a5c2fc969634b65236d0e6e4c3b2d392b2a4e4f299b268f8b1ca6587cc9a34e34a5c6c8bc6d3c6652e4caae5958f934d2a95ac9c56f1598d28dca63e1c86dc9e27270763393964f2a8d8e4cb0f8c9675c998d29f86963ac69b26634f268d5394e5361b1cb2abc9919ce271f1991e607b265f143e607722b9f9350f0bc31e5199e2cbe32c958dca6339338c6e3319cae58b24ce972bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_47 : T1 0x1bb56ca4642f1609846 ∧ T1 0x6a17c3b56ca4642f1609846 :=
  ⟨ck 17 0x7171c9b134c79548d97298cfca3a38b89ce31bc366952a961b2e3ca678d16cca62de0f519a71a2671b8cf27c63a63532e31b16c5b99332398fcaa26ad64d8ce5499c2e7160f1f91a53935c3c583d96346af238cce3f285d6332cb8e4cc6d2e3499c566e33929ca994b9cab11b8d97266473e4633ca98b60fc558e18fe169ca62cbca4e525cac728e7c2e534b31c99e5724d8e4ae5326729e34729e35f, ck 18 0x1c94f1a635c663caa8ca8f37255a32672a78d49f25939361c6acf036ce2c713b856994f19653726397291e313dc391b949cca5f8c71b1655930ff1990f8cc99e52af11b8c45e9c98f95946cc5c9e4ccc6a55c2b31ce4c6f29358d71a994ce4be0ec3a3666332bc96c8d8d92bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_48 : T1 0x4a17c3b56ca4642f1609846 ∧ T1 0x7107c3b56ca4642f1609846 :=
  ⟨ck 17 0xa3c1dc6a70f158d4d16e57271856ca57195e43b394b271979319cac1d8cf28db0e27166e56314fca338c9f93438dc69b268e52ce2c76333c98762ce2ccfc651d18f19634f19728f863728ec1b8f0ea3338ccf8ac7298b632f24f16958b95934f18c9f269f131c6c65971aa5b0ea933899d2ca73e3158f523aca6585a9b2b78d1970e71986d8e473e52c6934e6571a9ac38798dc95f, ck 17 0x4338e4d331f1a8ccd2f0b93469d8cb478718f165c632761f18b97871a5c93ca9a784e83d938bc636277199c64b85b8b2e5ca94d951b166c58de319c3a593fc34e58e3486c7c6362695c5f071e531d930b7307a7e54671938a729dc92798732caf18cd6171f84bca9ca726670ce586c4fc8b83cace2a5b3c65a352a5678ce3470f64d4b836d2b1bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_49 : T1 0x197609107c3b56ca4642f1609846 ∧ T1 0x117609107c3b56ca4642f1609846 :=
  ⟨ck 15 0xd171a2d8d14f13b86653ca38cfc663595384e3c952d8f85c1b7268d8e7254cb8e31f94596869f2699729998de352c38ba64f0d91e2c939e59718e34b16e5331b936273c635837bc8d22db0eca89cf926725c6e33328d964f1a8c6c78d39c696372a4ac5e58e4f8c4a36ec6f, ck 19 0x528e9652c2db8e47c94ba32e3261f1b8670e3f24e4c9670ec339e3198f29a790eca4578cf265594e3cb239547e32d2939933b137c630e3633c9598d4ce2b2a63e5326654f19866de3473c39a8d2d8c9be270f0eca39331bc3aa5334c371c793529c3a4cd652fc8c7388e9d954719f18cc6f914f2633c93a391c6c6d944e6738d4a3cc7c959686b2a36e54b31e2b19e3783d30dc62e331a9d278b392f26a2ace519cf161b62b2b2b199cb8b458bce1d31653dc8e4e8c9b2b625cc79631a5cbc63159d925729e2df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_50 : T1 0xa09107c3b56ca4642f1609846 ∧ T1 0x376a796ca4642f1609846 :=
  ⟨ck 20 0x71c394cf324c6e4ae2c63e1c7139f162cb38c72e71a638d619ca70e66e34ae471e531caf2a934e51c55964f4994ce366cae3349c72c9b930e53ca98f0ae4abae5458ce55c6a392758d71961e587378ccca66732c65a8ad465b26e56706cba2dca2b656578d524bc9caca9532b2af166371998b646b65e4b330ce718e364752d926e1c66c6c969c9f1a6562d5b2a1e54b8c671ce4d3c63198ee467592d2f2633aa551e5519955793498f1c5c7c4b479386d94b32671a1c7e1ca8d635d8c6c8f62a75c6564ce50f6346d0e4d6b2b6353153e26d4ad9158e35c9949b9c9279e34ac667f, ck 16 0xacc94b19e1e5473c8cc78e2d332b9325496caf13c3a3961f8c64e933c8ac78e53c1e8b8bf2663896e52c3d14e46db2a32c789d9c67c3932ad198b25f0d98f9325c3b24a5f8d18e7170e53173f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_51 : T1 0x6f876a796ca4642f1609846 ∧ T1 0xdccf876a796ca4642f1609846 :=
  ⟨ck 16 0x12d1a658d498ec9caf125c793c25e50cdf0e2597953c4e685723a51b31a7e26c3378b1b3c651c6e54ca87e1d22e5c69e2993c3672a58764cb1bf0d6562e06e8b781e30fc2d393e1c98bc98b1f95434f4659b1f, ck 17 0x9c56c8db0ce2d8ce32c72966338cb78cb2e31e2cd29896fc958c64f89b94761a35c351a765c2da23f29695339329cacc6e4cb8cc9f885e339c65a32dd2a36716a4e31b8cac9b97c963998d1b618dc72a671b945c67159cb91a54e731b928f293c6992f0d83cba329cb26f2389ad68d078fc663e43d1993938f14b3b2668b7942f261dc395932cf078cd98cb8d594d93f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_52 : T1 0x9ccf876a796ca4642f1609846 ∧ T1 0x12796ca4642f1609846 :=
  ⟨ck 17 0x191f0e3c3a46e5c394ab29cb2b8ace52971b259cb8ac6d1991e36c66e52b1cca3f11d8c5c62cbb932ac3c58f179332993721b394f2b0be312ec8f1cc8ab2c8f8e34cfc68cd94d4d13587e2c96788bc3b8ac47c625672f19659c946b38e1b94cf93264dc332f1a45b64d9c92e356e31b12d329e61c7ca1e9b223b32b6346d8cd2a74573f, ck 19 0x2a9caa89b672a9965939346971b94cca35963e49cb279519b2ae273519993c69671a7c56171c99e1c794d23b1e29cc632b63e34633391f4aaf19938e19972ca997952ac3c9c68f94cacae332c54f8953964bc55d198d38d79194f0d965b196339e15c4373c55a856d93c662bf0b4783d58d8d1b17c25673868ec3c4b39c2ce8d24f70cdb8cac69467398f931d18cf1c648de5c3197933ca38d8cb9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed1 : ClosedState 218 (red1, blue1) :=
(br 70 (br 120 q1_0.1 (br 122 q1_0.2 (br 138 (br 88 q1_1.1 (br 118 q1_1.2 q1_2.1)) (br 98 q1_2.2 (br 114 (br 94 q1_3.1 q1_3.2) (br 82 q1_4.1 (br 74 q1_4.2 (br 130 (br 42 q1_5.1 q1_5.2) q1_6.1)))))))) (br 76 (br 88 (br 122 q1_6.2 (br 50 q1_7.1 (br 138 q1_7.2 q1_8.1))) (br 94 (br 120 q1_8.2 (br 72 q1_9.1 (br 64 q1_9.2 (br 104 q1_10.1 (br 96 q1_10.2 (br 128 q1_11.1 q1_11.2)))))) (br 91 (br 128 q1_12.1 (br 64 q1_12.2 (br 104 q1_13.1 q1_13.2))) (br 118 q1_14.1 (br 100 q1_14.2 (br 121 q1_15.1 q1_15.2)))))) (br 88 (br 96 (br 74 q1_16.1 q1_16.2) (br 126 (br 82 q1_17.1 (br 130 q1_17.2 q1_18.1)) (br 116 (br 94 q1_18.2 (br 95 q1_19.1 q1_19.2)) (br 46 (br 74 q1_20.1 (br 72 q1_20.2 (br 71 q1_21.1 q1_21.2))) (br 136 (br 138 q1_22.1 (br 74 q1_22.2 (br 130 q1_23.1 (br 90 q1_23.2 q1_24.1)))) (br 146 (br 71 (br 42 q1_24.2 (br 140 q1_25.1 q1_25.2)) (br 81 q1_26.1 (br 91 q1_26.2 q1_27.1))) (br 26 (br 156 q1_27.2 (br 166 q1_28.1 q1_28.2)) q1_29.1))))))) (br 94 (br 72 (br 81 q1_29.2 q1_30.1) (br 120 (br 64 q1_30.2 q1_31.1) (br 64 (br 84 q1_31.2 (br 81 q1_32.1 q1_32.2)) (br 104 q1_33.1 (br 96 q1_33.2 (br 40 (br 68 q1_34.1 q1_34.2) (br 48 (br 136 q1_35.1 (br 128 q1_35.2 (br 152 q1_36.1 q1_36.2))) (br 32 q1_37.1 q1_37.2)))))))) (br 100 (br 82 q1_38.1 (br 80 (br 91 q1_38.2 q1_39.1) (br 74 q1_39.2 (br 72 q1_40.1 (br 78 q1_40.2 q1_41.1))))) (br 82 (br 118 q1_41.2 (br 124 (br 98 q1_42.1 (br 99 q1_42.2 q1_43.1)) (br 115 q1_43.2 (br 127 q1_44.1 (br 121 (br 98 q1_44.2 (br 93 q1_45.1 q1_45.2)) (br 136 q1_46.1 q1_46.2)))))) (br 91 (br 118 q1_47.1 (br 124 (br 80 q1_47.2 q1_48.1) (br 136 q1_48.2 (br 130 (br 46 q1_49.1 q1_49.2) q1_50.1)))) (br 79 (br 118 q1_50.2 (br 124 q1_51.1 (br 115 q1_51.2 q1_52.1))) q1_52.2))))))))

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

private abbrev T0 (z : Nat) := C (follow 16 (red0, blue0) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_0 : T0 0x6f54a ∧ T0 0xd98f54a :=
  ⟨ck 17 0x18d1bc5a9c667138d95ca8db18e61b24f83d2af0e2d1e4c38f8c6b31ca594cbb1632d62a73ca665932fca8679390f86369c570f70e8ce3494e7946ac65ae1b0e572669c4bf2964363e1cd1651bca53ca698f287e52a707c1e8e472af23a6198f2367e2a1df28ea272a63b93329633ca1dc9398c73c8e38b26f138c58cbe4d21b9ca6794ad2cf93432eb2938e61ccc98e72e538c72679c278c6ce4f1879596532ccdf, ck 18 0x26651b2ae49974a49f0b2b62e72274ee4ac72af0e38e94d9886f1c57916729a3e1c92b78c2cf189dca0eb71839b9631e37c996550e319ee5287934a32f255c7c564b4cf9551989e236c7c693469fc8e330b94e2be2c8e49c676531af28e15b8c6bc659586f8b3270d964d19d29e337254e4e346d8595d38ce318fc9651d6558adc9516e39e32ac5f1278cb236958f1989cb19b2bc98c7e32c714e532728d379e4af⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_1 : T0 0x35ea9198f54a ∧ T0 0x25ea9198f54a :=
  ⟨ck 17 0x4c3c58cab934732e549e52a3c6c5a7270b38733c599364fc58d949b48f90d9cbc351b8d5c363a8758c99379334a6363749a4c7ca656958f947270cb93c9667ca563652b2c68f2a365972647e51ac6724f2965ca58be2c570da53c696533878cf1a938b78c96b2b2a8b1b23793270d9f28d9395b2398e4cccdf, ck 19 0x34b1b4c363997151e63958c78dc96470eb3c472b9893e55236f18e1c678ac9f2a63538d4c6d8c39c972790d939a3caa6929d9f263839c9c56e26e27293c66c86e4cc67632d3199be32714e70ce660db630eb0ce783c7295786a5cb26f1331e546e31671f95323c25e4ce1d29e27253cf16a6274aacc98d978cb1b32395a6e3466a71f09e949b269cc79e4c698e572959385b8ca695cb1f2929b38b393c8cba4ce3634b1e2939c8d6e1d3467c351b8e58cb4be1c6a4d85b724e8d8d1f19872e86ae45ac52e1ebf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_2 : T0 0x6c94829198f54a ∧ T0 0x4c94829198f54a :=
  ⟨ck 17 0x5c19e2b4cbca362d8b4ac53ab25e1d267915b32725998de46ca5c59a7c9a5538e46346c99c9ee4a4c73c9a51e1b1de32caa93c6595e4cca712d868e7c3a564c7933caa338d61cfc60ee331ca679531e19b43c64cce2d19f9469f, ck 16 0x4b32ac9a1e51f19a65c634d64c98f623d70e730c38ee4aa393e2c9952dc397c8e36472ccb28e5e4c99c59e543635cae4729c8bc3a599533e4721f1aca9661dc63c2e4cb92f292e38ce18f263d0e6f1a62b8ad98cf950f1b1a46371c66f066e349d8ccd955c1e45e7c99472b2719e962c654f2633c46ca65e3652c6dc39a1cb2f8a9c98b2e3c39c3c2cd8d92ac67954a652e9c6647f158c79529e71a552e4c9a372a8b99e2c5b1be2ac99d1946b2f298e1d2a378a371ec93994c6c66ca792c971c3c95e4d272bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_3 : T0 0xd93084829198f54a ∧ T0 0x993084829198f54a :=
  ⟨ck 19 0x5078ccf21c72e55955ca5c94e538ce32f196471b1ae0e5971958ae5cf22ac78966371f2a693193c791b15caa87e1cb9059d874657730e64d1a5cae623be4469e347c2c71ae67c686ad2ab91761750de334a92b4fc5a3652d28de54c3cb279233c59233f16789c6a8edca2ae9319d197c66526ca6719a38f8d1cca3786d1ab871179c664e7156378c670dcab9322dca93b0f288ddc670b664de270e58d64ad33c52e4cbc5f, ck 19 0x722e2bc66c3a650dca9793295c8cef09e3311a6f43a3394b278c7e32b26c5b53262e5587c6e24cf0d9ccaa39c3a57c568b324d92f86a538d1bc8b9f1987871e4b4e329c5e5331a65c4de43ca9899cfc34b91e4c1d939c9ca639b169a4c8dc64f1f8cb172b15945d94b465e273c992ba96c91cbe29567199c1ce554d0fc558b998ab478b1b2b8ca9f14967a545e32996e29ca93f2548f65326e35271f92666cb16acc5c65e1cb48ce72c6672a66463d95394cd3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_4 : T0 0xcd1084829198f54a ∧ T0 0x3a2900d1084829198f54a :=
  ⟨ck 22 0xa2b592e7229b9ca6c8e8e6ca6a315b92792739472ce1b2993c6bca46c993e46c33e1c3c6e0b6a58cf4c5e3472b2e32732996595c68cce58ccc678bcab1a37948c764f194c6dca29e70da571a2e34ae55786d1a5359277076565ca6562e5723f1989e4d15b8cb658d1b2ab2e3293e0f2a396338cbe192d936638d4a95e4e3c2d3e470e59ca7164dc9634b2fc63664d64d271e2973930e5c6ce1729c695e334c479b1acc6b94595c663ca6e47469c67858dcb239ca5a353c34f1a471d87c1da6e299c996ca8dc3962dc8e98d87c3a2b38cd78d1b2a9b0e8f1971a4b62cabc366c91eca9478e0f3f, ck 20 0x49c99c65c398e54aec58ecc8d8792e1e471c7ca68b0e5c9c338d68e5c8e78372e319c6c5e4a729b86b93519f2a46b3a38c7995469358d33c4e8b39cab293b28739e54b0f28bc55966e54a67236ccf2619d61a9c1e3ca57913267b1e4ace26b16b2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_5 : T0 0x758a2900d1084829198f54a ∧ T0 0x558a2900d1084829198f54a :=
  ⟨ck 19 0x30f26728f1a64b651e338dc94c72ce4cecab18ad8796592c6ca7ca66546e1ce4e5167259c68de493728cf29c669c9b0ee0f2c659c6e5487671b0dce3165d0af0e5bc630cdb1639c6b9525b8c6d2ca7267954c6c98b2b653ce25c3c70ec3aca6598ccca6e27c99b2e4ccaca3e35348fc6994b2e5870f06b971b8c5b25ca8e79271c6c8cce5f, ck 19 0x331c71994b31659c66592f166932de2b3498adca3617791cb929c5b23b934a70dc3d932af2929ea649cc66789cac5b51d92ca6c99f0e9932b8e5629c51bc95e4a9365c9b23cc3b83b52b2c56f2592e16b2e4b928c6ecc8e6e1d91b2cc671c39338ce350ec7166e5794c99ca71672ca961c79364ccbc68d86e2b1d91cf158e653a4b2e3278cce5729633932cdc392ccb9654ab2c791de328e4d4bc633647a5c65a49d8cd8d37294d3932a6caca794c4fc5a633630f49b83c5d1f259639724ea4cb2c65c2ec58f8c367931df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_6 : T0 0x6eb2a100d1084829198f54a ∧ T0 0xd34eb2a100d1084829198f54a :=
  ⟨ck 17 0x14d16ca565718738731679329b933459ca36c59f2932e4a3ce516e3728c785d6567094e5394be2e4ce2acce1c672c99bc58b1b8e35328cfc6694b2e5466cacae48d9b0f8cc398e4e3c369c670db24d667919a71c7c5a652b2e45ca3c63e2a31e5cb1c49c71786e79552647715cb168cf8c9657328e4acbb21e47f, ck 17 0x4c6a934e37187c8e64dc695594cb1ac6714cbe4c72969c9f1a4b646e54ccb89c6c7199e334b3c1d64e2d268f9319e34aa6f2a539a1744f266e551c65caa4e678a73644d9c66726d94a734a32e8dc8e5595727c0f2794ace338c956f0c626de2d44e64f1965e4cd1a52b4f16e265c69f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_7 : T0 0x1b5934eb2a100d1084829198f54a ∧ T0 0x135934eb2a100d1084829198f54a :=
  ⟨ck 22 0x334746cc4cb652ba54ae5354955ce172e171ace52cac6694ae4cf3ca652c66e4b2e4ce4ac9c716c6c659672994e71b956471f0b6965c3a467a472d93c392ec69a6656543bca8cc71a5cc6b933495b89a3cc665c4cee0e35c56c6c8ae46d87e2c8e6c959c99f158a729e35923d26e5319a3738a63c1f3139938ad8f0e7164ad9ca998e4e1e323cd939e4ccccaa36362d3c9639ca4cf19a4e4b479361b46c67c66c9b91731b8d3645b2c6a62d9726a3659c3e472c647a71a933a6f, ck 19 0x2269e5574a4e1d6c9954e4e5718c69c72666e3529caa5c7315a5e32ac65617e2b31ce0761acf258e6c63a594cb8b4ab98d9571989cc5f2698cb8c76633e330b639c693c8e664d992b9634de32393634cb5c4ae593c6635c66335e41f26539ca51e54dc54d396394b2e1c7167c6964e4d2c65a33c95bca364e5326cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_8 : T0 0xe8a2c2a100d1084829198f54a ∧ T0 0xa8a2c2a100d1084829198f54a :=
  ⟨ck 19 0x4d0f1c66966672631e5398b34f161d38d652ce333c9872b865b32ae19c9764c9e471c5b19718e5c5a4b1e3c8ce339392f8ca6ca5c6c46d995724caa9e29d945b64f29383676657c68d4a71b92e392b2e4cc3b1c267c32e70cda2f23978972b1b1caa658b62c672b86d64b927719651d61dc63319e4d64c8b738c8dc9b1fcaa629cd92c99e5472a356e32671e51ad1b33259370d66671a92e52cb62c7938fca99364b61cc79499c61b739319c5c69667199e242ff, ck 19 0x1cb1671a8a726c9f28765392a7c61b3652cf263591d38e46c746672651ce1be32cc5c6672b165c3c396398cce49b8e371a638c9e27662cccf933194e5c38e333ca64e2d2e47c998be4b2719a65c9c695393671478cec67c696364ce592c4f26699cb28b58e54ce327caa4e39e32c722f2a726728e5ca58e45b632e792b3246f0e38ca71b39349f1a2d92719f94b286f1b254b8adf166346cac64b657931ae32a8b87f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_9 : T0 0xd342c2a100d1084829198f54a ∧ T0 0x9342c2a100d1084829198f54a :=
  ⟨ck 14 0x1329a1f258ce4e364f2a51caf1658d29e4b2ce4b3ca62b659273323e4c938e785e530fc67, ck 19 0x71c72a67268f2363664e4c64f1e1a38f199c636563c7870f1aa6937278a1ec372366572a3a78d1ca6c392e5f25963364b2c791b391b2b23b2363719b056d946ca5f24cb2e4d964cf2658de526c55c6972939992ce54e3670d9365877159992b8ad8cd19723cace532b1b1bc9958d331cb26371e59372659a2cb0e788db237395339165b1de4695393c6a34f18b963c6671961e3f28d95a33317932b1728de5392e31ca719598c78dc68cdc2b993cc8a7678672665c4da7299c8ce4b8b499e4cb9ca5665c2cb914f945dc6467632b1e58d64cf91c5c958e954719e4acaf1a47c8d98cca73c1e52c6e3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_10 : T0 0x1a94ca984a ∧ T0 0x348294ca984a :=
  ⟨ck 17 0x344cccbc5933c36567295c5a1f2ac62b3945738b18d3f24d8e529a1d947e31a652f9526678caa9c98f23f269638e32339651ae3e34597714e4e34730d65c98e5719364f92c2bc9ca6633f, ck 17 0xc991e486dcbb245d2978b4cf28d1e52b32a37ca4b62570e519e56370e98d4f85b49a92bc598d2be4cd1993ca4e58c6f2aa4fc593662e1e5258d967913ca9b253f0c6b1b8729c6e4746d92ca9c2d159e95caa8b4f922b7258c7724e56f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_11 : T0 0x69a48294ca984a ∧ T0 0x49a48294ca984a :=
  ⟨ck 18 0x4a570ba27652c34e2d78cac725672665399ca5f11b4b2a65b2e49cb15a7871e4a7192be595496b2a727c91e1d631a61dc3ca93597857324d7c98e4c8b8e4f8b0ec39b2a8e53953c87659531be331c95a4f24e6a59531bb18d9656339785f, ck 20 0x129749938ad94e333c94e66478accf1c59538cd953c8e2d13e31c6a4f8ac678c719347f29638b237941f19646ce572786cb31a64cadc2ce63e1b2b2715cce2752b86cc67238e42675ce54af295ca53944db91f2932f95468dc1e2b652f25296e2b13ec8cae263e1bc63872e4ce33c63a46995ce31bf25331e589b30f8cacc38f94d3873278686de4a5c5c99c8e1ccad2578d9c631b585c6d92b65c2ea1d9472b1ae4b32f8c33c9391771919d31e67941bb263c564f159651ce31c65e4d3c6653387712c3dca53a5532a338be532672598be1cb8b53f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_12 : T0 0x352930ca984a ∧ T0 0x6c452930ca984a :=
  ⟨ck 16 0x43c8f1c3399546b38b28ddc8b591cb392cf2656571994a8dc565b1647b94c5c65a54b8c6dc7c9663338b3156c56e34a724ec61b2e3653c4e36782d1af1bc3a270f8d5a523e5345a371c8de1d16ca633c4f22e3794d49663a3c8d94ce55c38f2686df2994d92b52a76392572d8caac33ab0ce587670ea3a5e3439599c698accce394af1e33451cf268ec34e5938f0ec698772635f, ck 16 0xcb22ec566c6a473c8e3646c5f19628ee319e526792b0b59c8ce5c83fc5598ce64d94ca94f25a8cf26896de4ad1949ba3e3331ca5c3a64b3655c4e4b3f0741f8b33298d5c9949f1a8cd1ec962ae786b277151b28e7298d654e55e32e174646739c698e7926ca953e4b16589ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_13 : T0 0x4c452930ca984a ∧ T0 0x350130ca984a :=
  ⟨ck 19 0x437191c5e531f0b32ce54d2dc6314f8925bc54b678c7319cf21c2b78e1cc34ec5e4b34995c68cd8f161abc5a34533cc36ca794d3e527c51ba4694f2933a2cbe54aa352b2f198acdc671a9b22e3f0e60f18db1653998dc6a58c6ce3159d955371352e46e1cf1652e4a5cb18de783c317b198f236199e3653319fca6a5170ba2b62d78d298d346e4cd64c9c7e352c670d8d325cf8b2b298ce5701fac9649db8b4663631e4e62ccc6f1649c79c49cd932c791de2936525cf2a2e1c3f18d9596361d297f, ck 17 0x1a1f34a3670772a31e30df1a69c34ace25c78d350e5c5c69786c68f14dc6551b94b0ee4be315ca6532fc58d2c6a53e470f123ce7c4e9836173c673869b2683f295c668c7970c5be09e719b0ce3f233165c70e6794b238f9439c86e593c9a3c3a6a467f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_14 : T0 0xd4a3450130ca984a ∧ T0 0x94a3450130ca984a :=
  ⟨ck 16 0x346b1c13b62ce72a595970760f954ab9346c9719e2c72e436dc5661d8b3297947263caa95295e559534f90f3215cde532670c6e63f2619cc3c9ae1c86d93c1e71f0ba58c9c9e52b268e7195e4559c58e47c91f12e42ff, ck 20 0x315863cb8d2c96cb0bb934c9897327c53955236772a95e2367318733c98c9d874ab7265968b2be1d0d2d9716b2716950eace32b859b3c31e4cfca36562cce32b19d1b254d93790b6168f2f2479170f1ae4c78ccf259f2982f3859c3968dc38e34c6a7e5272a65c617b8a7339454b1637b227c49ce29cc553e33e165d09e59c6647f158d2ab1664da5552ae178d2c8dc6f8ab189ce7190e978c795ca958cbe4a71949af0ba338b79326ac1f4b158d3c58dc4b8c583b72a9c65e71529695e34c66998ade2ccfc69613ce4d293c9c9979468f1e2caccc4ce658b329e4b3c58e333e4c6cb269662ce46791dca96276352c6a6f0a7a85cc67e1971b3194bc5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_15 : T0 0x1914803450130ca984a ∧ T0 0x1114803450130ca984a :=
  ⟨ck 22 0xca564362ab67ca538b0f4acc934b8ee4accb1f146b9588db8f234ad262de3949c791d91a5f2a6329b8b15e72a632b962296ec6f1690d61bc18f8bc611f71a8fc8e0dc35ca1f8d4acab1f1a69178cae4b89cc6a95e43cca3c65f0d2b870bb9474c956652f22c78ce703cce378d1b1c93989cec666ca2c7f, ck 16 0xa9c3672639c9a3698a5d1b8c3b8b499cb972946cce47273193364fc3925967861f19b871717c91b8e0db8c2f874c595258ddc3635b8a96373238e4e4a8f8b654f225c8ce8df931a934670fca4672d952b94ccf1a58764c959cbf234ea525791d265e5465c3558a57259caf198e1e2cd8f931cc9a2c9f18e964e1c73259697c1d8790de0f25f28e50f1c363f8cc8dc59ca1ccf166393372558e4789d726a19e2ce5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_16 : T0 0x8803450130ca984a ∧ T0 0x1bb538984a :=
  ⟨ck 17 0x1d48ccc5e337139467c532c1fc39947632b0cc7f1a4e58b23c57138c3f8b172966572c999e1d23728f1a5945371f164763465ca5e45718b9e4c6ca5599f22e4d29ca46f8364794f0cc93cf83d2c8e874ec38c6ff1996538ccc5672a391e932d1565f1a9a43b19e4de543928de29c8f0cbe3313f0e92d385b8cc339c578a1b732f8d07b0d91bc65c58b19e46b91363790edc518f61736529be4d3459b16385cab94b271bc59a8d1c71a36729af2467c871b1e3926372c369f9527286c4fc8b5327f, ck 24 0xc72b1998d651c3b8c8e8f922a5e4b0fc6396350b685b33b2e740f91afc61cb63958b525719f0c78b5253c98ec1b4f0e4ccf91d28cc3f298b9c6a7863b1a6319cfc4d948ec3ca64e51b47c4ac71e9c8f91cc9a586b1e47c96c4e871e1c399c397c52c6726a79e52732a36365519f0d2796723a87e12e6ca9f0a5b2ae2c8f2a6cb0ee1595e32b4e2c7263d24b64db2b874c63c3b1c693c4bb83c338e5722fc365839c79343ab0cee1b21d94ac9e4f8cd26c8f28b3272a8ce7ca664c5b2e2f88c57b7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_17 : T0 0x685643b538984a ∧ T0 0x485643b538984a :=
  ⟨ck 14 0x154372c9ca1c5e346c2d8e6f298e1d2ae2cac1de2f12b14e87a7833c9ca593f, ck 19 0x11a593395c6371925c7872e3ca58c725cae4a7329e41be28eb2a6713396363394a999472fc1796ca9163fca2d8c65b8b46715995c93679438763c52cee4669c69e4b25958dc98b47c663c8ce394f8a70cd8cf257295365f0e2e26ce25b328b32f0728dbf18e3513b622f2719e3138d38f8967295cc59969478b3c35e53262d87d1b8a28bb6c66566370d4aae3e51b27234e533f194c7932d18e5c1e65c65e3346aca49b8f8d324cb27b138eca95e322f232f29394d86d6549783d297c6ac998dc9919ae44f94af8729a527965c94f2791c9687726718e83d78d1c946bd2a1e32f195632e728d693f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_18 : T0 0x6b0643b538984a ∧ T0 0xdccb0643b538984a :=
  ⟨ck 19 0x1269370c78e716537187672939a351e34b634794e1d2c66c8e71ae354a547c2e7c52a78b398c6a38d23e55ca9463cb89ce712e2ce783338e518ee7161cae5173972a99398acda4f95471b147c38738ccab86f26c8386be33315ca5cae70ad89e7c395862e718e0db64f83c6c58dc652ce718e1cb8acf21acd8b6718de2cd29b25670e6965ca655965e31c9a359c5876c6a1b6546b2a5f291cf18e61b3bc964ccc1ca71b91d89cf93171167e32728e8cce62f387498e58dc57c61b3933198f891b6c5437594df, ck 20 0x529386e54e3319cb934d2ae4d9713274b3954e2b4a6ccb2a67ca638cccac9c99e33871a598d9725993786cb1e52b195b3ca1a3e70cd62b5299ca3f28cae349cb24c6bf2364d8c9a791c38c7e5954c78b331a6765268e34af299f168c70cba2f8c86d61cb2f32639384fc1e2d8f9515c92ae370e2d649ccb1e3c4f21d65652de263872ec9878dca61cac5b2e274c65b1a3cfc34aca94f64cb24ec5ae518dd1a71b8c5ca3ca631e38d2d2e53c878665ce546b2b391f1a6874bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_19 : T0 0x379ad9ccb0643b538984a ∧ T0 0x6f879ad9ccb0643b538984a :=
  ⟨ck 18 0x12d2722b6b0d2e58f18e0e7c369c623d16b9654c6c671b2f0e329e2971cae23ce2d3c5664cc9e33933951c711e64f951f2a666334acb295c9659e472c71a7149e51cb86ccf0e8f8c3a6791c7169cc5b3c663649758d2ce2cc8bb4e0e71a1a7c62672ae3e4b1b46b11eb92cc698c8f0f1e554cf14e931e9c63f, ck 15 0xc6c664724e6e34b8cb8d1f1a1cc6e70e61d94e4b1e534b49ca9a2df03d1cac783716e23f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_20 : T0 0xe20f879ad9ccb0643b538984a ∧ T0 0xa20f879ad9ccb0643b538984a :=
  ⟨ck 15 0xd0f2338d65ca64dc926e51c678ccce3c99992ce472ac2da37927c4ba94b2695c6c6a33f18679368b19c938d3e14e718be433cf2596546ce32c65cae2ab50b9e4af, ck 22 0x49b25c51d933632e5159c3ca79c5539958ccad91698e53c9c99399e332e2b34a4b8d64d5c719659479f291e4d632b199e550ec63e346e4abc32e36529c39c69ac9956632f8c6b3198dc587c536b2a9596ca9b8c2d64e63cb29a47f1a2b8e1b29c999e346c61b2e718ce63338dcb950e472e4ce3c5c692a4e4d1e73319a3397a32f239a7945ac67272332b8f2693262f98ab7139a3c3658e2cb45f928bc699729a638e5934c78a5d70ce6338723973e2a8993cc5f0cae664b32791e3c5a58c5be318ae1d8cf187399c330e7b0d2e89ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_21 : T0 0x3522d9ccb0643b538984a ∧ T0 0x2522d9ccb0643b538984a :=
  ⟨ck 17 0x14c6cc59c64e3c89c9b9c387c66954acc993c61b792b0b8f26338cad2976626f944dbc399964b339468f29397164f94c6c662ce8e4ca7c958d5c8e63f132a76346c3e5537, ck 20 0x1b272a964d7196632b38cd6532d971963934e2d92c726e53c62c74399c1d8de1c74b325e34a38edc25b46793329e3318dc8f2a58ce1ce339331b8c7258cb3f2694b915b86b3649b3c8cd86d993e545c93c6c85d83c7e3193633c8c7a1dcc6a5645d3c649cd86cb2e315b3c3a331e2ca8f1a78a71e52a7299f28b9e52c6c66621f1719e2cf0b2e1e38b722678d9f0b82dd87342ec3b9318d9c58e6392776474c8c799d91ac36a5f1691c7919c672a738c34ec58f1d9319b326c86ce1e0cfc959394d92c76ca98b9335c6919eb927168e37158c67c2d96919c72692e39ec54b6332dca938ce559329cac6aa7e4b32c8acaeca9c9b2962c99df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_22 : T0 0x35aa8138984a ∧ T0 0xd726c5aa8138984a :=
  ⟨ck 18 0x233c5b25523f0aa764ad633343c56ccc9654e5953718ebc82f87334b15b8b19cab1652f2338b178d37299371943e65e1d18e1fc36a5589b25e1d2b1a729a3e518e83c7c338dc596728d6961d93326e1e1d0e394dc57e44e3c9538bc926738cde18d6706b33393c654cae1ace47c38ce4977caa1a6c6c5a6b85ac9b11acd98c7c66536939e3272c6c15f898b71c9f, ck 14 0x19cc8ec927933c3631e35616ca72b94b370c7258f9433e34aadc991ad91716bc1e38d89c6f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_23 : T0 0x1b31726c5aa8138984a ∧ T0 0x1331726c5aa8138984a :=
  ⟨ck 15 0x5a61f231b7191c71b0ecbc87268e7901fca7c66958e2e26c5e2cc6cb8d309e27939c58de532c95ca3b28ee30f2b0ce5c6ca2c6ac5bf1a6365523b13a31be55299f, ck 19 0x34c9b298ce931dc3aa718b9728e50dc68db29e269cbc6632e4c636e64d1a72730e372ac6a33634e1d785b1cac70e4367cae51b32698e1de5153cbca173634e3471669e1cd329970de30e98f8c6729c68d611f729965361ca6f0f931661f2a76350e62d93c98e934bc1f2632afc62d896728cf65343b932a5ca5616ce1ec5994d68cf9459726c5b2a15e1ce474bc526e2b2a5725cc33e378b42eca53c68c7c94ce5934b29cee0e2bc568c53f12d392fc6321f83961ce54a9d19f43663651dc64b5e328bc07d1e2e1d0ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_24 : T0 0x1b25086c5aa8138984a ∧ T0 0x35b325086c5aa8138984a :=
  ⟨ck 15 0x372ab0d662b0e3ca3e2d1b91c7293b931cc7c954cae53912f2e49b950733ca986fc8c96478b794c3b0cf18be51ac72997c658cc3c9a59728d99e2ccc3b16c3a1d92765e0e3c9c961cc6be52b2cb07b19cf, ck 23 0x6c94e8e327c63935652a8b664d61b27c9719e316c76551b16e4a5762c654cf18b731679346c8f23a5ca72a2e361ddc83e867279266723632f0db85cc69c7195998d1e32795f11e471c1e633716b8bc99651e25c99e4c954e19c6f2653b8c6a3394af2ac5e31ca78cc974c67c3a62d299699c7264be4d0f1a53e5332b23e91591e719d952d1b1cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_25 : T0 0x25b325086c5aa8138984a ∧ T0 0x1b11086c5aa8138984a :=
  ⟨ck 18 0x26671ca86d4a707b8ccc4cec59718e346f9499871c6ab39462f18c67c4fca716f138c7156572c652f1e4726e63507d1a629cac7c9a958cb64b3652f22e2d8cca71979327c9a54e4cb2e35e3319d0d6ca3a4e570e3f0ce4c6e471723ca9e19c2f0f12e4cf85cca5c8e353c865e72665636333271b25f8acb2671a6664b4b2ae32ce553c92b952cb2b3999c968b7869519bc39946f14b879159df, ck 20 0x189f198b8a6e5ca30e6cf29645e392664dcac53e4b2371693724793c52d59933935c5f2a318d9c3e32664e586d1e3ca473255c2df8d459c72c7286d3e463725951b2f0a9e619b2c593f8731a565cc65519e353c9338d31956e38e35538c9c792770731e4e31f24b934d85636c69e3319c9fc8cc3e5259978ab2b1e531b2a72e525c896f3198cf262be4c4e4f328d65794ac71a361dca8f18cce53318f0e8ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_26 : T0 0x352311086c5aa8138984a ∧ T0 0x68c52311086c5aa8138984a :=
  ⟨ck 20 0x34cb1b2364b72372636570b98ce4cb64a3e31c72abc987152fca333874966f0e60e8f238d3c64f932d4333629b964f8b1cc8ce4697169bc3a2b3f131c86e52af16657872c6c62c761c3697c33e523386f151f18764749c63c9e5914f16572be0e19bd14e725278a9718b7878a71e34c6ca37f03cc36358caccf83b0ce3c559945a7c361c9a4f1f94cc667171a68e38cc3aa97253a79c36271cb911bf16a3394c70de2e5331f8717345a5329c7c61cab8b459e0f1cc63b8c559cb2a3b8ccc66372fc270e5c64dc8b8d3e23c8e53c53933786a2ce519c9b89c6f0cce58c3cb0f3f, ck 19 0x311b8c72f25c9c0af96c698e471b1e4b19e31ad0abc539f1698d8b0c78b3ca395c995389f0b62cce332333e47386ac7169f91c6716937263b18e712c6ea2c6f2a393e4a65693c9b25c967229e2f1934ec8e51e1b472e5265e30db3c65a52ea15c9a7216e39f91c33c69a4f2f0d949c5b8c36d0e8f139d1665a38d54e5e351671991f24cf2a8dc68f94a31bb23a9329b2f8cd28758dc37198f1a6874df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_27 : T0 0x48c52311086c5aa8138984a ∧ T0 0xcb29f5a28138984a :=
  ⟨ck 16 0x5496743ca64ba44be2c6670e3a7258e5f14785971b838fc8b4c6a6c69c3e3492b98dc99ac8ee23c74b2a526df05e6331ca32d8f15679163ca2cbc691e395f18d1e29b19b8d2c6c2a7c347871e31b3c8e9394f21e646715f86d29b26653e287c4e670d9f, ck 19 0x4b4acb1371a4e5c9370cae518dcc6c8afc5932b65323d931e33264fc94cb319ca393e52aa6c96ca3e525b19719b929c9c99655ca6a56329d8cd3e351a572a570e3634f193879c986e55f296331c78c6ce46c72b946c8e63b1f19a564c6e3345d15e1adc696932c1f92c63c78e347263726a5cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_28 : T0 0x18d0b29f5a28138984a ∧ T0 0x10d0b29f5a28138984a :=
  ⟨ck 16 0x134666516d9ca398ce332c6e30afc69964a9ccc966e4cb8d1c5ca3c697c95899393ce3321f0be27257ca92cc3965c8ec7866c6b9076c972a7c9649c3e28bd1e2c971f, ck 17 0x239c99ca986cf0b4b9867c31b19e2ac7923b26c6f0e918f1e31e5174ac718f856d1966726591bc592e34a3fc630f932e44ce527e49c6363c8dc9e18d7159397254e2e4cf94b19ac6563e2d0e7168ec9978c6c6539958ce1d29f1a634bc3a1d87564e529be0bc6593711d91d8cf18ccd895e1a6c6e2d2a6cb1fc4e4e4e19c9d923c86d9592378c67ce2c85e370b9631e34e4dc4d953c1b95931d91b19e52b61cde48cf163919c5963f0e8cce0e577918af22d72ca3874f264d91bc59632ca5e35f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_29 : T0 0x1a15489f5a28138984a ∧ T0 0x388215489f5a28138984a :=
  ⟨ck 14 0x55461dca32e8f0e1d1961fc8784f247f0d871ce4c9b4ab1670e62a765f24d25e1cd1e2c6f19558e97, ck 19 0x6d45571a38d8c9f1960f8f1a7261e5938b526731ae1d670c3e2ce5ca5494f86e4ab268f26c6955391b38cf0ce43d86ccbc398cb72a654e61778a71969959b199b188f2ae34cc791f8d1f28e54e32e193ca3c2de2571725936570e69e5342e2b38ce2d2a671b8ccae34f92278e47712e85e3c70cb8e33f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_30 : T0 0x288215489f5a28138984a ∧ T0 0x1ac1489f5a28138984a :=
  ⟨ck 18 0x693c656c69c878d85ec472b8af296531e5c698ce27436e2364f2e26d1a5c5a5635c5999ca8ce0d793e2a729c8a9da5c99934b95298f2a65d931bf29431de4a791a6956e43b496e2ab3233b949b2c5a54cca35c579392cbc9599871e30f4c6e23de2b0f1372caa63459dc9395a46d1dca5a455cdf0d1598c9d59c582fe28b63ca9b22d970e655325e45b61b8d323e46794cd2be0d968be3474938cb8ce2cb18fc3a4e38d48bdc6665662d2e18f652b1967f, ck 17 0xc6670e57163713923c69cb8ccae362d19b1e324d9c98e726e315970d8dc31e5297c5f11e278d90ee32cc38e47e4734b29f14e8d632e345e34e1b19a3f0cb88f61959ca6338a5c93c999caf258e1cab25be251b8cf194738d1b49797952b325987c9a318f1e3337191e43678e2c68cfc52ace2cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_31 : T0 0x35e2c1489f5a28138984a ∧ T0 0x6b65e2c1489f5a28138984a :=
  ⟨ck 15 0xc625bb25954ce4e2d45663c68d1b3f18e4cb2a952ee1b2f28d48cb2ce3e2c8e4d94f139a3e2d1cc6879c19e59561b6523bcf0785e51b1ac929d871f943c9591b4719f299c3365639519f90db293633ca873f, ck 18 0x58771995363cab1a26d83ccc6378971a70e3478ce45f8ccc3adc65962c1f3916e32953792ce51cac365478cce55c663e4a5c565a1b3e237299671938c73c98c96cb3f1a19ca6cb89c716ace552cc32db1abc263e549b0eb92357305e3c586f865b31ca93951e95c98cb383b4c6bc64af86717287339394f0ab2e38b8fca33a64730e361f07395c966b8ccc5363ca4e8c56c7c6529f84e9c659386df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_32 : T0 0xd24b65e2c1489f5a28138984a ∧ T0 0x924b65e2c1489f5a28138984a :=
  ⟨ck 18 0x49c4eb2ab13a398d1a399c6658dc718e6332f8b2c70db0b9e332bc6592b1e29b28d9cf164d998cab2a47c9c8d38f0d9b18ca7873c6a6e4b465c563c6678b2ca364f89b4c9a725667256873c66633338d95f1a1cb6558a38d3395c363c55b89663c670f91c666c6563ca3f, ck 18 0x31339c363721c3b9391e52b461c5f259a655c9a47e4ca7c63635278e2b9c98ce1ce586c5e4c9b1a34e954f13a1b78b32a664dc56794ac563b89c6b49a3c945fcaa2b63538a6c6cc9ac64c5b8af85b299c61ce786729a5ce346c6c6c33a9392e71a58e3925af0ea338e4e52cc972b9270e671f8d512d1e4e2cc578d3ca6372981db64c56e4c3f913c7249e5b0d9964b397921e52e46c6e4c7c6879f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_33 : T0 0x1af54aec5a28138984a ∧ T0 0x12f54aec5a28138984a :=
  ⟨ck 17 0x12ca959725a2b9525e32c670c7c8e2fc364718de0eccf0e6586c78d1b952e474b265716a1e713a3596e52a4af1722cf18e4e353c4e59594d71663a34e3397c3259c3e23e2717195e4aacc696719cc59f298d652b32a9593738cd25b1a653e171c9cc79139c970b8df26363178b946e34c78d1a99f, ck 20 0x118ce465f258dc385e58c5c969e5547923d2c993c1e3f1968d2ad8d60f171ca9277184cf9e32c683672f139b2656361f22e2978e515fc91b91d50e5595671c728d99565e32647c361a3b4f2533f2a471b6941b0f6561dc2b8e1dc5971479177950e999570b95635932af291a798f25e54a58f22761764a79c9b0da1b32e2f8cc6a9714ce4673c69952e5319ec8ce3a5e455b29c64dc3b2878d8cd93f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_34 : T0 0x1a114aec5a28138984a ∧ T0 0x3322114aec5a28138984a :=
  ⟨ck 17 0xa1e46bca8e338c6cb931b14ec649b9394de532365c6a33f238d645761d9166534f2aa333ca3b8b48d9e33258d8b6f2559259e4661ce7868de23c63b16330e7f0e870f26698f8b4e1c8ec6c6c92e370d62b0d9e4764be29ac9c6a7078cdca1c7931e3f10fa32939cc93b18d8b39e1b319872e278cf19a56e4c66e2b2726718ad3c3b1a391d9724b9a6591e439f15646b9473e3471368b3c8e1f895c6653b2633391b2cb8ae3f, ck 21 0x1b19c3a86d1e45d239f03b5c694cb2638d2ae4af21e2d95c8e62f24e70764cd94b46f9316a4c9e33651f2a663c2d9618e5fc52e4d946b2727949b2a2b4e5e2c6aab8d52c958d94ae45af1638d38b89c679e1b51c39b326970b8dc6b196c6337126e64e1c39e333469738cd19de516515ae34b3c956392d52f0d587712734aae157386c7f0da34d319663b8726719cd18d8f8ac6378a96d0e78d1b42b8f0c7646c79643cb7872c8d397303a7299c7934e4c7f03e1d4b8ad91c33e45c6c594b3c946c9e363e449f18e3a295c65f0cd0ee43936e5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_35 : T0 0x68c322114aec5a28138984a ∧ T0 0x48c322114aec5a28138984a :=
  ⟨ck 20 0x28b672b26c56d1a876358d394a7392c95ca67870ec7c52e46e532b8cb637234b93ca965956163e32b8ce3342dc399c5595361f8965cc994f42b4e3a594e52c63e32ccaaf94723714cc6ac6e2dc5a926e5c56f285c3e4a648edc586e98f93364a1e347899f164a67b26383b17f26a6664caa9e2c39f, ck 19 0x341f2572a9651e55c98d5947349c4cf1a5e5163b63438e723635370d94eca68d1eca95950f8794cd38f9533270cce3729965333e32ca5a32cb6331ac7c87591e19634af2978dc62f1a4b8978ccb5e2b4ca72c62738d866729cb8d2e3c2e38f160e9ae2b29be5498cbc9987172bc8e5c664d4e2d2f2561a78d1a63cb8d2c8dbf0d27289770e86bb8cac369716953c86d938d5e2b129e1f0f8c71c9964dc98ec93ae1cb158a74a9f2964e32f0d1cae4caa3b2639951de48b33cf0d391ce3269c6a728fca9916d195e472c6c4cae5c58da671938e4fe1b2c6c5664ac715e749994e3664c9c5794c77954958737097ca8ad98b1c9f199872a7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_36 : T0 0x342af548ec5a28138984a ∧ T0 0x71042af548ec5a28138984a :=
  ⟨ck 16 0x31b29ac6696274e70b2e946c5bc33996362dc654d39319ca59f1a8d8d58c3a7287d2b8654c6e5f1471c4e59726c6372693b931d26638bc2fc68b3951c7233794b28e0ec7e332c6d2f2a938c7197931971a7624f2b1a359f, ck 17 0xd19967198d598f2c664e32ce551ac9e1d326e1729e1accc5a716f258cae38ce564d93394aa1dcb435939e523ca5674a87995f24d98d8cab9332ac62e2cb95ca1d8af265938dc9a39e1ac8d1e5c66c9398733e351b299cb29bc4ce3391d1d94b58732b26579199746a5c53639e31b0e8e64f1a59e468c7ce1d16cbc69474a789ccc5c66999728de5332ca57299672a8cb8cf2a664e1ce58f0d2b2c9b87476595e1a5c968d99c5c8f89d1ac1e478cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_37 : T0 0xe491042af548ec5a28138984a ∧ T0 0x1ba2491042af548ec5a28138984a :=
  ⟨ck 16 0x151ca1ce345bc9936352e5529cacf26a3725313b8ca6e34c5f1939346cae1b46cb1a9dc638e4d1b98cce1b90973ca656572ca8df0e594cb8d49971987e4c94f2f263324df, ck 17 0xc6c638b26e528ecae31a7c398746f231e386e4a649c7c98f2678c674553cca1d871ce34fc9a8b43b650f27664c6d2c6a59ce34c8ae33c3f28e31c8dc5a3e532c87951b3ca8b78d2cacc7075a56c96639c2e79471b19397c63946b38d2714e3b2a5e1b1c952ae4ce1c7c59172b8b2a578f198d23ce2e532cc4fc39653f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_38 : T0 0x13a2491042af548ec5a28138984a ∧ T0 0x6c7732f548ec5a28138984a :=
  ⟨ck 18 0x532a71c8e2c8fa533c6a6531ab9372589d8cc9c8cf8c739037c578cd1c66c5995789974b1c6a571a87e52cb11ba5c1e1d8dc334e2b6319c3e4972785c1fca19b6362c71b1967c9661b38d12d9572f1951979367c1e2c72a6678c996ca47658f865765264bca6936353c1e65e3312ce5361c9e4ab27c9339541e770e5366338d43a5cbf, ck 17 0x52b18f31a2b6563631c61dc8ef2a358ccb530e0ebe2ccc5972b18de49d8b707626d1e2b3178d7268ac6e1ccc2ba87c31b9e1b28f18f833ca638b3c5e55c99872ae46ccb85b29d1a55b94ae549d2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_39 : T0 0xd88c7732f548ec5a28138984a ∧ T0 0x988c7732f548ec5a28138984a :=
  ⟨ck 16 0x531ac9934ce32b4f2664b6338c93ca8bc68d3e43d85715a4d1df2394e2e41e3e330db136e45c9e4b23c3e2cb1c9c2c797ca3a4ad9651587b263c794719e52714f1bc3a48ec3ae23e168bca37251f169e29959c3724e7c1e4c972e46e54a6578724d63c3c6367871c69971a3c99f, ck 19 0x4c6b2c4e5704f84ee3466c3594e385f0d8b5939331e349e570ea631b98c746d952acf07398717e4a71964b7239c6390f1f0c63c653f1a4cd349b9519e43df1a34e273391b1b872b198c78d72b92cca95e31c4e872af18cfc8e33656338c7346944f93ca724de5172a970b89c7728e38ce2cbc66983d9c6652c6e43e33c659336332e52d792c63d2c38f18e61b724d93316e59ca59937874cb2a7298bc663c4e6591b8d2caf1936936631dca56564e34f93272a8dc56959718ab1e46e84ed1f14b9532c9e38ae4acdc968c78a3cc9e0f272346d95e467c8e5933933391c9c3a71e19c671a7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_40 : T0 0xd0af8732f548ec5a28138984a ∧ T0 0x1bf10af8732f548ec5a28138984a :=
  ⟨ck 16 0x5465c633c6547722d1e31b23c9cb928e72965670e39e5198dc6a98cfc95a1d986d198d6c2e3e52377268b64743c38f09b4eb951c61af2592cb99c53963792c8b5c358e16dc593338be52c9694d399527ca7298e54ab9586cbf, ck 18 0x4c9ac98d93c38e4ab3c3938d0f28db0de2e472a57c54b8d63833b0d3863f293e43b87383b315917635c33b8714ce438df0e54f255c35ca7c2d6329e0f392e4a7232cf04eee1b0e4d5c53b93715332b8c3cb61cc6c665572a538c71f0ea1cb31c5f953319964b2b4e4c7e32f239369594c9e51ca1b31a763c9a6365943f8ca9553c61f8b24d632c78ec58ce4c7c998e43b27e29c5a39c88ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_41 : T0 0x3883f10af8732f548ec5a28138984a ∧ T0 0x724883f10af8732f548ec5a28138984a :=
  ⟨ck 18 0x33ca2d2b8cf259c5a4e84f672a5326e2b32e362d2539ca78c657198d6770d8c6d4b1b2a6e319b178cb85b3326f264ad62a1f272a5a3e4cab03e5ce4cccc4e3c8e8b8de54992e4c5b2f138cae7139f0671e4d18bc2f18caec8e8d7164d873e3239c61bf1960e693b94b26c96c9d1ae2ac72a4ec34e3ca8accb863ce34f8370cc7c36c965b158b958d7919c59f, ck 17 0x3472972659725c1719e33c61b1ce2c9c66725399e546ca705e46caf25b91998f19c2e3b9165c8ce597265b9191dc95653c3a2cf0e8b2b25fca38ce1d2c9c2ce4d3c6c792c6e307664f267236e53319c36670e7c3644f311cf0d8b34f92c6786726c93ca5395f1a394ca78d18cf1994e1778cac98b2ba3724ce7153a3e1999c66c996269b1bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_42 : T0 0x524883f10af8732f548ec5a28138984a ∧ T0 0xdfcf8732f548ec5a28138984a :=
  ⟨ck 17 0x5c9b24e54c992cf894f1b43a36786b3c991b89e0acf62bc5196e61c78ce4b4633c38f28f25998de52ad30d94e52fca9561573265e4a970fca52b1b8ae693165c9636338e334c378b4a73c58d6685c729bc59968a71b8d953319c7e4d164dca9c662d1e1b1f28c6e49c9e2cbc98b0ee4672ca4d7899c672591df198e5333653c1e58f8cc70c78ad970d93935c89b6364dca394cae631c4f64cb2cf194726e34cf871725ca654c7c998c6f2993632ccf22d8d87f, ck 18 0x31d0e31bc8e1ae5ca33323646f28d78d48f23a66f131e52ca59c8e728f0e59277864e972593f03d8e32ae2c64de51997c33964b8cc9d923c5b15a372e4a63c6f28b6338c7634b199d989b654999c568ec9e2a3c3a2da73c616ce31e19c99e2a51cf2a2dc59331bc593869cae1c6e4af8370eca62e71c938c9b8d0ce739c93b919ca719c6597265339e43a94ae467e29c635c38d9d2aab195278f23ab25a2e54c6e4b1fc65656391365729e1d2b386866e5c5938c67c4acc78b1e1f198d6331ca67f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_43 : T0 0x362bc9fcf8732f548ec5a28138984a ∧ T0 0x6ba62bc9fcf8732f548ec5a28138984a :=
  ⟨ck 19 0x130f0d93478f11e4658f199692f1ca2eb92665718f1b2a70e86c6cb99e4d2b1b28d71364cd651f8d4c51ce63718e717c569342eca7258f865738c72c726b22e67c353384ee6325f2959396272c58dc5b8b4a9a8f8b4a76472b91cca6c32e5673c693634b94ac56c5c364cb99e34c5a5934e497ca58d8ccf19636635f, ck 15 0x66ca716364b2f1a47991cf198e269ca79329b8c964f19c6b2ae332f13650cd93d8c65f1a38d92ca9d328d8ab728d3878cf8c3c938f255acb94a56728cf16e51c9719b198cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_44 : T0 0xd70ba62bc9fcf8732f548ec5a28138984a ∧ T0 0x970ba62bc9fcf8732f548ec5a28138984a :=
  ⟨ck 15 0x31c8cf2364c3f18e8dc6662ace15cb3c8e4e170f383b324e53c964dc9e349732e3266cc98ae339f2664e934791724f2e1ce4c3cb29a954f29b0ce5e317263ca8d671b872a95b2a55c293e47c994f1a4b9f, ck 18 0xc672a714f299359532c63771ac8c679671615d994f1a3178cd16c31e5e4b32398c7c61bc4af82dd28fc58cb8e32b93319b2a3398dcb29664b639e2372e170ec9a58cfc66333394d62b2695b870eccaa578b2b47c64b8ce92c4eb86c368d1f29978c735066cf1a661e465df0da872a5b86673932cb16e2751ca538a5cf0e5b924dc63389767296395e529c70ea4bc65938ccf26e326743995c8758d8731f19c68a6731e49b1e35718d6394f81e519e71a4cb395713998cdf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_45 : T0 0x3823c9fcf8732f548ec5a28138984a ∧ T0 0x710823c9fcf8732f548ec5a28138984a :=
  ⟨ck 19 0xcd189e34b4e5716593199c7c94e6938c67c34a659c7268f932ae65237372a447b2790d8abc19d98729f29366578899c66762d38d1f13b6532c63c93538d65c526e8e5e1674c3b18a6d947338cf1a2b2d8ab455b2a79558ad0e73c32b5a0e72e53712d8d63339579548ec65671b2656949d869d8cc6b16f0d2c7271b85c65cac359f164b94b954b648ef191c78d87277233631ad8b165b19e32c8edf2a39274c6992e54be55329c672b95194f0e5c98d9529796326caf8c665648f38f19e1b29c4e4b927c6538f233f, ck 19 0x1267268d992d27236f228dc71a9e1cd94e2719d38c99b29915caf0b91cee51c6a5af0ce1e338cc9727278372b3c8d95329791c91dcb2f1649ce5516c99cae3295caf09c70f8d9325ca6994cce5334e336535ca64b2cb92372e2cce56570e58d963f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_46 : T0 0xd6110823c9fcf8732f548ec5a28138984a ∧ T0 0x96110823c9fcf8732f548ec5a28138984a :=
  ⟨ck 14 0x11b159c99654f26476339326c6e5315c57c9994e1b6360f4ad946b2e534cf2632b85cd8674ce1cd2a5c5695653c565664e53f1a6558e4cc6ccb8d0d9f, ck 20 0x11cc32bac665cab28b92acf2a30d9e3670b5999326c69571e5259716b1667932cca564f19934bca2ce6534bc9e30f2a2e72aa6c9e1acb261d1f196cc585ce61df2932a9e4e939654d1a5e1d1b2365a4d959c8d8d31d958ab323f2663629b7269665b899c938f2ca71aa4e569c665967c4e58c9b4b8a9c6c6678719d958ace25a6ca8e1b706d9e4cc6cb1acac668db1962593cf933169c99ca656cb2ac68b3e333319665c9b2a73c59a4ac6e4674ca8d2f1996978d1ac9a9e1b4b2398f0ee196571ca9f1274a6721d24bca5e1f198778732e53326ca98d8f2a6a3399572a6a57933264eb23e4cc359cc8f198ce59f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_47 : T0 0x6a342af148ec5a28138984a ∧ T0 0xd50a342af148ec5a28138984a :=
  ⟨ck 18 0x112d393718b1cae1b1ae52f0d9439cf24d8b9632c74992b9538d3e3292d949b651bc58f0e987786c1cf2732361f19bc96360d98dc36b92e346719cb8b46a4e70b2e3597925995c87a52bc9a3f289e6263c934f83b238f318cb671a1b6553652b8cf18f187a7caa3588dc6c4ae9c3b92c656338c6fc64b8d8c39caca63e1cb1b25a65795138d64b9e0ce2d8dc6c699c6338b1a3e545df, ck 16 0x1d655c9a674563c664e51b25b0eb8b2cb29f19986e53271c4e663c58b6e351b2a70e6593f2990e3e34ac931de5344b67269953ca7c92d8e274b3196378671c6531ab8de54d2655ca671a5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_48 : T0 0x1a9950a342af148ec5a28138984a ∧ T0 0x129950a342af148ec5a28138984a :=
  ⟨ck 19 0x123ca5a572347897c9631a5e32cc66f1473995c3663658b4f187a392b1ca93b294be1ce54cad485733933932c7c69953953f18c9b8e47263765193cbc6566325e551ae51992f19c65f234e64ce362d258de2c6c96b31a9e54ca6c8e64d3b2bc3a5638ca71b8c69693c6564e3ca2d94f91cb26722d6e2665672a93c9e1c6539c69f, ck 19 0x132a995a6317728d171ce474b2b29e2dc38c6d1cb8b51b22e5f0e394cbc643e1ce347194c76a1c5b94f26a6397931c4e6a6c8b94b139e32f0d94f259a49f8c789d0d386c7c9961e52b25e2d27ca945ca31fc694765656516cfc92c6e29c8dc66c8778d346a65543597b246d7392966726ce532672b2879386719caf2913947c93b1e0f2c65f92ca99b1a58da2b54ab71326794d872f14e350ef8d24b3654cf2998ae31e3728d3077943c65652ee4bc6564cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_49 : T0 0xe4a6442af148ec5a28138984a ∧ T0 0xa4a6442af148ec5a28138984a :=
  ⟨ck 16 0x4b18f06e553c98783cab2c6e2ab291f89b265cc33c6938fc93a0dc4e2c9de51b1a33e3515b3c49e38b4731ac3e2d1c58b959cae45b2718d95bca964ccd38cd658c58f23725999654af928e46e199dd1ae1c366372a685cf9349a95793438f06dc3972934cb1799f, ck 19 0xc38ca765364cc3c670e579352b1c5b9439cb92ca72cacbc8b4b4b1a78b6332a71e1d2f156a4e655272679c98aa5392ae3e2a4d8bcb13661731bc2ea34bc78719b18b1d8d1bc64e2ae33e2d3187c6b16a3b28d9972636516b478cacbe4cd15638cccf23a64b8dc9397c594ce329e4665646cbca716943e634f8c3d0cf262f4635653cf0e330ec6b9946566671993b8a961dc64f91a33c6671e31b2a1e34f23c96c8ac98fc85e52b2a959e4bc99993391c719399cc9e4c96c794b3e4672664d87c39595e497263ca33635c2ce57c9523e3633159e3318dc98ee4d64d191bc6e1ac27964e2af19e1d28b633ca8e2b2a7c662cd8c996e2ca97c31e8671b87f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_50 : T0 0x1a8ca86442af148ec5a28138984a ∧ T0 0x128ca86442af148ec5a28138984a :=
  ⟨ck 20 0x14cc9399719947278b23c7199f15634acf138c9d9171b159cf29986c7278acce31e34c65c63e534ab278cb19f18cd938b3296f0e564b1a8f13ca8b8f0acce6b94633713633c99958bb29546372cb978c36c3699c670e3790e54e71666370c6cce2bf296359652a671a65627794a59657919b1370d31f86718cf291b33c53967c58da349c6ce34b1cae2b91b26e52664bd2c57253b136593579170e19f86b0dc6399791ad18f0d69c55971658ccdc8b0fbca4e1c4f156c66e534ad2a571aca8dae33265e470d9c4cb9ca99f, ck 22 0x199c8b2ca78d87c3a94c5c63e4f194ce076c4d8f856f198b8cca39e269c658f0cad8cbf19318e875e62b31a95cac695e25687ca5c5f0e1e5994c6e47178d4b2692e4e4e5c62e88ac57ca633e85d3c6592bc632e363327931b8d49f0b8d994cd62cb0e786caf0e9572358d4cb29678e52737c31b1d8c9cc638f2725e4ad328f139c61d9479e33468bc661b791716385b713b2399947313e78d23a32e1ca8dca79725a8c9e4725791ca1e1f8577c8c71e8a3cce3261bc9b298e35c3665924bc67b8974392cb2f91b138d2ca697e2c3b235665c6a631f23496d8cc9f1958d3718e699f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_51 : T0 0x1b90a86442af148ec5a28138984a ∧ T0 0x362390a86442af148ec5a28138984a :=
  ⟨ck 18 0x52b2972b3185c2ee2d9c1ccb997195874e715338cce4a738b324b395c6f19951e3253e4ccc6721ce33868f2f87472a4ce5e19a4ad947ca637227ae43c36c663633cc2e928f64cb3c58b1f0b878771967954c69c7172363c963c9994a4f2f28ca78cc67c91d8cb4c3b87f187694a3c6b2e2c9c4ec1e62cb959174672e1ca7e270e4f0e3931b720f91e3954f89cb2c65c59f24ac9a35c996595c17ae1b0dc69e4f, ck 15 0x51d195c959718ce2e1c99caab386c631e5cb0ee55169971958ec65f24d8c51be2571a4cac78caf19a7c966878a571e46cb0e72591b38792de31b29b2368c7e31c961cb8de35486e77⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_52 : T0 0x63462390a86442af148ec5a28138984a ∧ T0 0x43462390a86442af148ec5a28138984a :=
  ⟨ck 20 0x11c9672965869c67156c98b933f1a8d3961e6548cb93b234dc59961e2cafc4798d30de52d23959ca65c4e399c4d8af858f1b2338b2e4aade34b24f29e31637256d23964b7c3aa46a6a3c63c99e1c5c9ac92771a2e38de4971b0cf8ccc64e552e2b16e5332597c998d8c77894e1e589b946e345f2a1b4f26658ae16cb83d794a657291d8f289ce4b3c639964d38acc6e29cab387f26358c97478d1c33c9b0c766e272a8e2f25938f85b316963b872959674339c475865938f3630fc95646791ce54ccf9472ca58e985cc7293e2b319f0d951f2964f18d9394e59329c95b319e5472b1a7c6654ab11e59ce5478b49672e33167f, ck 15 0x12cb138af07959951b0d7c3a46e3c63863e466d8b1f10ee98cd87946ce2c1e87ca7c694c68cf1a473c6792636b167198cf951b27178cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_53 : T0 0xd8265582f148ec5a28138984a ∧ T0 0x1ba18265582f148ec5a28138984a :=
  ⟨ck 18 0x327219d971a4ce0bca6c38dbc94b63386d1ae1d2368d7932cb23c8f8cac728dcaa794b19c8b3630d778ccc8d5c3c2e4b8acb994f1930bce4cc8d9f94b1a672a3c64ce34bc5646cafc5686635b934a8b3c96e464a7ca4da678ad2c2b89b5c636565ca5395f28ce354cb8d4b9391a2be351c7266c63a567c4e58a9ca9e299ca70f0bac6636358c6f8c394f2964b25bc96f, ck 15 0xb45cca1e17947c963a1e4cc78717271a93e1a92e2f24dce518cec7c68ae3471b8d2ae65474665cb38b51567868bcf0ae5178666b2e54978c9cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_54 : T0 0x32e3a18265582f148ec5a28138984a ∧ T0 0x22e3a18265582f148ec5a28138984a :=
  ⟨ck 13 0x8cf1c661b2e1cc9f21e2ce348de3274ac7919c791ad18f2595f1958cae2e4e30e3e4c71f28b8d29c789c72e314d94f268c3dcb92b7, ck 19 0x128e5cac66692f2a2ce4caf1947919716e51f191e3706e598ce6329c6a7ca39968c70f27c332991f16599e1656ccb2635e4b29ca670f0f3198b64f163389c9f8d23c98f22f18e9392e331939e31b7194e52671e631b32f8d238e31d94770768b2e43b8b949b178c99bca456d87169719ce4c5f8b328e72899da7073873c2b651b8c9b8f91b2b1a4d92ce370a7652a3ce54dc939331a337931726b4963f232b2c5d94b8b2c8f8ab3f24b8e9339323c795259d8c3c59caa8ccf18e86f8716c61e58dc98d972a69564b363e2c372876c9598ccbc689b325bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_55 : T0 0xcd865582f148ec5a28138984a ∧ T0 0x8d865582f148ec5a28138984a :=
  ⟨ck 18 0x1533266633319cb66355c31b1739b1a62ce4cc87e4385ecac9e34b3ca934e54ac731872dcae331724c6e36553c5651e297e2c96c8e93c52b99ca61e4b947370e8d1b959916cdc338cb97c634a38f36531d8d1c3b86959333c999691d8f874cac394b16f1a69595944f7146e49e54f2a87332e3609e3bf18b62c678ad2579492bc69932be343a993728e71a33272c338be2ac6f95249ab26bcb292b919e49c9cf94d529c2de54d1971393c559591c7169f2a1cbb2a2792ab1cc9aaf158cc8af89c8bf8b18d9538728fc1ce538dc654c717c68e1d16fc8b9649e1d0f25c69786e12b1e5ca31cec19e794671658af38b52b328bd232e1df, ck 18 0x132839d38f0ec362cc397ca8b650ec998ee4d3866653d1a367c936389371c666e199c78b0f2538cfc362ce391b1c5c71cae45c74395957478c95f265531b3926e527316e272b1ce0ecb2c6724e31ec8e3c8d2e35869e5728e98b4672be1c8dca9f1a298e718f2327c4ce98b362a95e4c9e19a72962df0d8d964b63e299ca93c5365138df23615d5b1361cd24db0dbe1a61ce35992d2cc73c8b29e2b94f2593591c5cab8b51e3c98d1d3961cc76363784cec8bcc64726cf1499ca794ce543b519e35f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_56 : T0 0xd1ac8582f148ec5a28138984a ∧ T0 0x1a411ac8582f148ec5a28138984a :=
  ⟨ck 20 0x1cad28b63694b3ca4e5964f19b249cac666b931b3652b33932c64d1bc6c69f21c9784ecc4e51a3f85c6c958d94fc36687394cd931ce158e47398b1c95f262e72998c7c8d8b8dc62e5326e1c78d7946974a52bb24ae33ca64f8698e4c6cae370dc691f8a9c6f2a4d8a7138ce1c69f8d4715b9541d9caae4b15f, ck 18 0x498c671bc1e932c99e332a33e2c665cb8c6ab5c5267a27230f94b8f293933e314f2998b652af18e9e518e9c69299e277187271e14edc1e21f63533ca4c4f9f1237961d863635e3871650f1af0de4b25671a6c633c6938cca4f7868b8dc64e65e530ec65665b0a3e329b0e678cc6726e4cdf23951d8cd1ae4c2f8d32c78698b8af1a67259e31c3638d95278c67e34b1a2da1cca6f18d955c965472b1e349cce538d0e3c3b13e19ca719772652d9315d15e4d2a9e1c9691be54c8dc67e326a551f1b15a372ca871bb14cc3b94fc8da51e30d8d72472b8c8bc727c8e167954e4af913584ef18d92719b89c9a3e45c67c9a31b278df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_57 : T0 0x12411ac8582f148ec5a28138984a ∧ T0 0x1aa5ccc8582f148ec5a28138984a :=
  ⟨ck 18 0x48b8d3c5c552339e2e16364be270f1e4cc3b1a9c398cc74f8b30e3cc639173c5bc387964e438d5c8f25933e343e329b2b1c5991b2fc1d38b8acd947198e565c65c6783d49c3a728b94e4b706e659558ab4f18d8d9331b99e4970db25c8d1e324d999717872b2be19c712739b0dc55a4791b382e7c3591937874f28d1e4d857f196617871b42f261f26332f2561cb8f94b19c5615cbc67164f8a31f16a37189c79c3a2c5f8d219bc345d15f1a593a55959329c5f0e622dc9e5178ab18cf38c69c9c87b871a58cff231caca3e25c55e1b495971b19479e45cca671993c6358f86c64ce2df, ck 18 0x7264c73964b1e370d955c8e563272bc9aa52e4cd931b8cae3172633391bc4e9c65935c9638c7868e738d16c99c6b8cf8a4758dc8d65c338b4fc29e45cc78b1aca9e2478f0d97941d3859cdc69a591f18e2d4e31c7c998b4c3e8f8d2353987631b9ca66670d965f22d2e553328e9c657928e2c8fc631cf61b31bc46b265c64d9307e1cb23f13634730bce4a2cf26f19b18b529678c73646c6f923b13b19a867663e27495c8eca63654f26969e49b2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_58 : T0 0x3602a5ccc8582f148ec5a28138984a ∧ T0 0x6c4602a5ccc8582f148ec5a28138984a :=
  ⟨ck 18 0x47299c5a4caf294e3c930f1e31cf1958d2a6c5e27c3494b5cb1b865ca4f0cd8c4f3f198ce19a791ac346e37865b28e6c963e4948dec5997c91d8c9b8748d78c9e3654cb654b1558d7c526e5472c63654c7e5319634e35c978b1c9c9a6646f8c94f25e2c8f0e64c6a6e25a53c8f17f198e5944bc4764cde076c9c1cace7919c72719c63a8dca3942b63f0e1c8ee4636c1ec6e34b1af835b2ca68dc58ce4d9a4bca5934f9333256571c9a8cdc98d2729938f92ac99c7ca9a728e36872e2fc5879386d0db1b933948f15b0d8dc5875f, ck 17 0x1b2c58c6e273962713caf18d62d58d3c3330a9ce33e0e71e1ad318d92d7191b1e3f262766389cc786c3b2e34e1c6e1c6c671c1e267e1c9c3c4da54f0e52fc2719b94d548f0e63791a70db0f19a7c4e4c71e253e4b49a8dc63b2a1c67478c5c7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_59 : T0 0x4c4602a5ccc8582f148ec5a28138984a ∧ T0 0x37ca79ccc8582f148ec5a28138984a :=
  ⟨ck 19 0x47131d872762672f0b8f295653381f324e4f8aa2dd20dcdb1a52e0e9c99c9e51b0fcaa52e641d656c9f8c2d3d1933643e53c6991c6e3393c64b2e0c97e62cca4e726699c720ece59f24e5a32f872c5838f9564c8f17165f2aa3394cab16e498e5cbe1b197168d1e1bca651ce516e34b1f0ae2e4d8b138f95617ca9932746a579594d3654d62d83dc638cc6c9b914e70e5e3272b934665a70ea96728cb9e352b28e94dc6533a3c9669595e51cca370ce56343af296b2653f8a66551b391365ca8759cf18bc8c63c5794c8e791b1bc2b658729e34665c4f21e4d978d1b1a963b18ff, ck 14 0x14c31f24d993398d58d1ca95f251e54cb22f95354978745ca99ce32947b1cc586e8be5329cb24d5ac9958e535f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_60 : T0 0x6f27ca79ccc8582f148ec5a28138984a ∧ T0 0x4f27ca79ccc8582f148ec5a28138984a :=
  ⟨ck 18 0x12a63d2a5a64d478ad22e5ca397c993a4b958d8ad25647c8dc35a5874b1ae394a63cf871726ca8c7637249ec6a61b6ca658ce27f055ce4789b49a31b2f26364b716361b4be34a974631eca2ce32b929c9d9531f18c78a5c5e1e1f1e496cb1a352bc5a58d51b6536467197c3658d8a8f932cfc8ce8b3499b1a6e4b86c71639978c393c2c9f0d8b3a50ef1856c9ae42f1caf2aa559946c6e1b3e43c3964f0cc679638cd88c3e7273c4b2a33c6672b8ade4b46ca36471b937263338d0fe174a49f18e49b2b89cb3e35289bc27b2a633c669372a2d8e8df, ck 18 0x4b30b93873215e332f219e4be2b26b1629f261cd8fca58dc5661b711b1e70d19879e1c9cca4ae46c73c686b83c3e51c365f934ab28da570d93b8b46ca46789dc5b2533f183e94cd950e738c8f2a56532f94c39c615c671aa65395e4cb17e458b3a47c53ab899706e3719ac2d971a6551b872c59e571658e34ac8dcb8d954f83718cd94b3c598b54e5326cdc998d661b4f18e3859d728b38b387f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_61 : T0 0x6a95b279ccc8582f148ec5a28138984a ∧ T0 0xd70a95b279ccc8582f148ec5a28138984a :=
  ⟨ck 19 0xa8ac56bcca63499f231ce2cab93c4e64ca366e0766c78ccca393c2cd95378cd317287a333871a5f238664f3ca568d3f2a9338d8cb2e26cb86b905ec699723ca5a353b22d958d1f8c33c598f1638cb727258b9317e46d2365b2c2c6e2db2958bc6a2ade1c38f1c325cc38f687f23698d934c8db918f12f8c59a4e34c9f19a59c0cf39e4cac70f0e724ee16b0b72e4c665636587718f0fc94e1cd85c63e0ed29c5e52c792ccad255593e34c2ed9349c989cc7e4a4d9465c7c9654e647c69f, ck 17 0x13322e3c90f6470ef0ce36964939cca7c6338b17872e62d199c5c9bca9664c67394ccab8743b16b234e61db1a92c7651e2cdf1650f193629dc68b38cd91b4cf2652f8d46ce2479c52bb234e37198e39595592d8e31599c9bc564731e4d43cbf0ce96646937328e999c91e35e26d2963e1acca5c962dc4e1f0791b71634b3926c6bf198cb2b8c791b1719564b2acb8c9f232db18cb86c378738acb71999919ca673e54c9b0d9c6a371a8ce25b2c56f0b65465e1cbc632717958d95f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_62 : T0 0x970a95b279ccc8582f148ec5a28138984a ∧ T0 0x6f85b279ccc8582f148ec5a28138984a :=
  ⟨ck 16 0xac33960ef3249f1398e4e646d2b2f2a29c27e25cce546b23b1a593f22c6c958d8f286e359c98ce2f8b2721f272aa54b8b38cf8d263c59b2a538d398b3924f1ae4e5199d27c46c78cac674be49c361bc684f38c3ca5b933941d8f2f1a9b18e2d391b2d278b391c9b237f, ck 17 0x5749a3715131b62e4b72e4b0db61c72a6334b8f1e459dc1cd2e496659cce52c71e519c36362f1a32de1731c8e53f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_63 : T0 0xde4f85b279ccc8582f148ec5a28138984a ∧ T0 0x1bf9e4f85b279ccc8582f148ec5a28138984a :=
  ⟨ck 20 0x1ac665278ca94e5ec8d1e36351e332a9e1a6ccb8cace52acc68cdc953993e4d29b1b28dc65958d94a3673658ca7ca661d2a792c3b1e648e1fe4ccc6559ca571970e655c532d95ca98b7858e747138dca694cbc9654bf0d1b267387467896c726c39b946cb326c9b91971a6b8c61cec1adc8d679472b26358c573ca2e7238dc7c32e6545966969e3261f29e548ec81ee5e3334c63f, ck 18 0x2ca1f19874378b8d13b8c598bc7261f2a2cc59ef268794b2672991d8f8d2a347721e5c9a547e15731993c785c636338dc4e393c39c8e4c5b38acbf151b4cb9591c78cb2699c93634be532a79324ec959c6992d86cf298b791c716729a51f1a2b67934b1ca2dc65993279332e19cad1e5c5a2e159e32b631bf1a525e538b866c971631c7e52672a3658e35cae2b49532cf9551d1f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0_128 : T0 0x13f9e4f85b279ccc8582f148ec5a28138984a :=
  ck 18 0x3296364f2a4d98f22e32b8b38af2998ca4d2e4b64f0e9564f91c5722cec3a565592e54ac5e52cb264fe52c6724e3ca8cdb90e647518e5f19a334978d18d3c9a9c6f03d2e18cf0cff0ea334cce49b170ce18f8cc9f1678d438b872f2636b22f0e5f251c798c8d8cc6f90ec7189b256799cb8c9c3c8d92e50efc61b62c78b18f38d1a9f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed0 : ClosedState 218 (red0, blue0) :=
(br 74 (br 122 q0_0.1 (br 102 q0_0.2 (br 82 (br 94 q0_1.1 q0_1.2) (br 72 (br 100 q0_2.1 q0_2.2) (br 132 (br 100 q0_3.1 q0_3.2) (br 52 q0_4.1 (br 32 (br 162 q0_4.2 (br 172 q0_5.1 q0_5.2)) (br 42 (br 117 q0_6.1 (br 77 q0_6.2 (br 107 q0_7.1 q0_7.2))) (br 22 (br 162 q0_8.1 q0_8.2) (br 77 q0_9.1 q0_9.2)))))))))) (br 76 (br 50 (br 82 q0_10.1 (br 72 q0_10.2 (br 77 q0_11.1 q0_11.2))) (br 38 (br 82 q0_12.1 (br 98 q0_12.2 q0_13.1)) (br 80 q0_13.2 (br 26 (br 82 q0_14.1 q0_14.2) (br 32 (br 34 q0_15.1 q0_15.2) q0_16.1))))) (br 78 (br 118 q0_16.2 (br 100 (br 66 q0_17.1 q0_17.2) (br 88 q0_18.1 (br 115 q0_18.2 (br 91 (br 121 q0_19.1 (br 124 q0_19.2 (br 136 q0_20.1 q0_20.2))) (br 82 q0_21.1 q0_21.2)))))) (br 80 (br 90 q0_22.1 (br 54 (br 92 q0_22.2 (br 102 q0_23.1 q0_23.2)) (br 66 (br 100 q0_24.1 (br 91 q0_24.2 q0_25.1)) (br 98 q0_25.2 (br 82 q0_26.1 (br 70 q0_26.2 q0_27.1)))))) (br 90 (br 79 (br 44 q0_27.2 (br 26 q0_28.1 q0_28.2)) (br 82 (br 66 q0_29.1 (br 136 q0_29.2 q0_30.1)) (br 88 q0_30.2 (br 94 q0_31.1 (br 91 q0_31.2 (br 73 q0_32.1 q0_32.2)))))) (br 118 (br 82 (br 94 q0_33.1 q0_33.2) (br 66 q0_34.1 (br 50 q0_34.2 (br 70 q0_35.1 q0_35.2)))) (br 82 (br 94 (br 66 q0_36.1 (br 136 q0_36.2 (br 146 q0_37.1 (br 116 q0_37.2 q0_38.1)))) (br 115 (br 99 q0_38.2 (br 98 q0_39.1 q0_39.2)) (br 124 (br 66 q0_40.1 (br 126 q0_40.2 (br 136 q0_41.1 (br 146 q0_41.2 q0_42.1)))) (br 127 q0_42.2 (br 121 (br 98 q0_43.1 (br 93 q0_43.2 (br 92 q0_44.1 q0_44.2))) (br 130 q0_45.1 (br 136 q0_45.2 (br 88 q0_46.1 q0_46.2)))))))) (br 94 (br 66 (br 81 q0_47.1 (br 84 q0_47.2 (br 83 q0_48.1 q0_48.2))) (br 50 (br 146 q0_49.1 q0_49.2) (br 42 (br 81 q0_50.1 q0_50.2) (br 114 q0_51.1 (br 98 q0_51.2 (br 26 q0_52.1 q0_52.2)))))) (br 88 (br 50 (br 96 q0_53.1 (br 116 q0_53.2 (br 46 q0_54.1 q0_54.2))) (br 54 q0_55.1 q0_55.2)) (br 100 (br 70 q0_56.1 (br 72 q0_56.2 q0_57.1)) (br 115 (br 84 q0_57.2 (br 96 q0_58.1 (br 98 q0_58.2 q0_59.1))) (br 79 (br 124 q0_59.2 (br 121 q0_60.1 q0_60.2)) (br 91 (br 84 q0_61.1 (br 92 q0_61.2 q0_62.1)) (br 124 q0_62.2 (br 121 q0_63.1 (br 127 q0_63.2 s0_128))))))))))))))))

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

private abbrev T1 (z : Nat) := C (follow 10 (red1, blue1) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_0 : T1 0x6bd5c ∧ T1 0xd48bd5c :=
  ⟨ck 17 0xf1b07a72a4b38b1c7c68e347278ad239e4745f198b9949b94f2a654d29791c6d25c8b98ca7f2398d1d81f9272a358f2966353e1c71c7248db29e49b3c3361ef1668ccb0de0f44d8f88eb3c27646b172e5463650ff258ad90db1985f89d945cc99c6b2938ae663e4ad27478d2919c2f71a36e298dcc5a6c6592b89c479b8b3c63a37269647f, ck 17 0x95662d4c9a970e378d34b389c5cb3169bca8c3c9933c9e1d2593ca63e54f19962698d4f953171a33c358d1de0f24e50df15a33791ca31e55caa94e32bca9325c9c67c664b1b2bf19a94c69d862f32636331b87c664cac967e51b263706e43c7c89e5718e7c52939e4ca723787962c1f0ec98b398c7e4c5b2725633cb1a9316b64cf91968dc6564e53c83b2e4af24e578a71a72636c5653c64da47c9a6538f2a31ab89733f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_1 : T1 0x948bd5c ∧ T1 0xd22bc5c :=
  ⟨ck 17 0x6d28e685d71966670cd9369c693274395783d31399ca3938f8a3653c62b3c536631db18b9378d18c5e350fca8d8e35953f1918f0779433b263c4bc2be213f25790ec3a62b32e319f259632e5263567c64d65545fc594da43cc9ac78663ca98dce4d15e54c8b668f1634792789c5d1ac658e7e34c696339333c59652d364b58d371878e46f8a61cd9194799e2a653cbc518eb1bc60c6de51a995e15cc6fc6476471e0eac999e5271b2713e318f27196c878cae593c68786d273ca94cb1b1e46be4ca744e58cb3c32f94d0cae51e729c3b05df, ck 19 0x12c68e4b4bc95933c66363619794aca6338f2872e3e4c559473c36e526c6cbc56a0cf395297949c6671a5e523c98b8e46c4f2bc6c2ce3664f80ed8b71a66709d66325c56e473c6953a4ccb8d1b1971965c8d3959e34a36ca4efc1e4cb1b94d916d169318fc95a79498d8dc583e370e58cd8e4e51cccb94d8c6c654f3c5647963364c70fc9a8c7873f187478573c10fe1c6594de32ae4ac692d8f28b4a3d8a4f2f8b23c68f19b169352e52671e346cfc479694b4a13dc8aca67874f189e263c3f92c6aac6399533c8e28dd970a59ce32de1c7263326e7296325f2619ce784aed19b14dc8e5398a78c73187f1959392f164d33871e7195626c7942e9974ab3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_2 : T1 0x368a9122bc5c ∧ T1 0x70068a9122bc5c :=
  ⟨ck 13 0xa5c398ec8ce7164ab963945a70fc60e697947c6472b2e531c9c63b919631b49af9349c5ca729f, ck 17 0x93b266393ca4378c9e3c661d8c6c3bc6a5a961d19f0c36c9e32378d1c4c789f9315363523c8e7ca4b94dc3af2a8d21e631f1a3ca653c667946cb918bc9e33330fc9936471e1cd32795159c3c7463719a31e4cdc3619de54938c9f2b7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_3 : T1 0xe210068a9122bc5c ∧ T1 0xa210068a9122bc5c :=
  ⟨ck 19 0x673296c65647633874964db2bcaa30de352cab2b91cb1a3f2561e0cf27ca90f0ce57928e4f2a615e5e3310e74f24e4c2f8c7633c9393593e0b9c61ce32d1e52be1ccab14cf1a5649cb94f26338d1bf168655b6246dc336caf2243b6c2ce786b4a3598d7163637138b178cf18d361c9e4c69f94aa4b8b3e54638d46b971a98dc9a3f18e39939470e2e4f0b93c62cd9c8d9716b83c6638e35c39e1963c9969c36592ce31f0db918ae566471b392bc32b62b478d1b0e39f1a65664c719f2a34a7e1ca5656b1b1866d8e4f89c658c7d459592f28d8c794f11f289d99f, ck 21 0x3187c2f14e7258ce15c33b4f0ce52e23a71e27325b264df2566392b8e2ac3670cbb298e32ccf946f13615c798d8d07cac7187a48f27c63682e63c673ca3363e0d933c651e31e586f23638e33e530b38dc696a25c3f2b238d8e1d3e18cb964c9f19b2e168db23a5c5934e297382e70fc358f8d433a3c63a54a5e2b199c7c68c9e545e51acb48df24ea1b16730f94c35c99c39e1d2707be51b0ea9c92e3654cec596192b95c933e1ce37198b8acc4f24f61da3649c6a46f1ca791f29691b237f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_4 : T1 0x38429122bc5c ∧ T1 0xccb1c8429122bc5c :=
  ⟨ck 21 0x8cce06f46e2ca58cdc9ae61b1634f45638cbc9a31d595c619fc68739618e372b9439473ca388f2a34fc59c668ae1c6cf2a8b5e1b1c98b9713873ca33b86d172c8f0e78b0c72e1e4d2c6bc639f161e9498cf654d3926cad8d4955c6b158dc997945971a51bc83f25978c72599716ca5c5ae54ac2791b2c56e51b0edf0e319c69e30db46558f8667264f6332b2b2a72f2339472b88ed58c9a738d39330e69572f29472b929b91b90db22e2e379464e9c3b88dc6b932ca86d5c39c6e54d4c8e94cd1e4c3a3bc83b8d1e4cce61d1b331f18b7298bb94b26c939b1964d8bc63e03b8c9ec4b2782fc958ac395f14acae2cb1c9ac98ff, ck 16 0x90f83e349a79166c6c561be329ca92e5f18d8ae2d86ce4d31b16664718fe331f2239e387457875461b39c9989fc565233e62f18cce172e433b2a7163635719e543b2e4aacc4b9c8cbc653f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_5 : T1 0x1930cb1c8429122bc5c ∧ T1 0x1130cb1c8429122bc5c :=
  ⟨ck 15 0x346659b26658f0e6c6994715f2a60f8679592ca5b19e18d3278f1b159b91c6c6352cb9c9bc513a5d91cce4b7, ck 21 0xc65c9cb0e5c69668cc67ca4f26332e5462cf1b943c4f855c3599c3d9198cf23cb29a86d9372927b26359262fc96333646c6cae4b29713e54acf0d9339336439e3458f21ee31c2dc6b0b38cfb28b646d2f07a2756790dacc5a58d29b8cb370d92e31d3c1dc98d636378ac59d2b3168b2cd264f17c770e30c7371ac1e36553e0e538d9478cb34f2372a51e338cf85719a672a23df2a5262f29790f1aa393723b9434e8f1c8e39e1a86cf149c9994f38cc9c6e54dc8ee51951f2b468b367186d8d0f87326e32695f0ae1cb1b8732f934d236934a7c926979398d1392c797316593f0ac7a471b2a91df295958e4678bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_6 : T1 0xcd11c8429122bc5c ∧ T1 0x1900d11c8429122bc5c :=
  ⟨ck 21 0x51d2c4e59538d561d8d1f24b1e32bc8792d9386c3b2a2bc336e5272bc69990ed2e1ce349cc5b871d61c9cb22b27c9561e46ccab1e545729e1cadc590dae71999e2b48d8f238dc369a3273945c9f87238f16656c58bb243b8fc64e4d836e1c68c99e269f2398cb9c6a68c56778a6534e5c699326e347e27436b191d74364cce1e52b1f29874ae32719e1c73c91e34e7ca8c7634674a357922f0ecb285cf872ca936c2b8bb264f932b22e5a79495c71653947c542f631f25906f1e4bf252d8b26783c6d431d9b19e345ad9332c0f3cf, ck 18 0x12c70e72c6647c878eca58695c8b672397a467267ca99463ac718ee2b4e2ce4c71b0ed22cef11e685e2b931e297871634f9326c66bc329cb196633c686bca1c4cf193e6262d5c5e794a6ca8bc879e46b0799692caae1f2654cd938c7c650f323e1c5b299786b23c9fca932788d73232716f91946f1617728f9416d895cf0da5c56f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_7 : T1 0x3a2100d11c8429122bc5c ∧ T1 0x2a2100d11c8429122bc5c :=
  ⟨ck 18 0xd459c36561dc364f0e9395c4ba3631cda487b2b1b9326c3b8b1a5c9678b316387c9999f2a331c9719e4674ab92cc3638d2f25a4eca3b293952e1c6fc58b86cc38de4c9d29b0e3e2c9d2a3ca78d2635712f2e54c4e3c1c5e333f24e2b983c59d8c69e52672c65f1a315e531c792a9c79472564ae4f0e3e31b258c7c61ce363ca58c9b62ac9f8c70ce9257c6926e5325397c2cc5c7952ce2f873295f, ck 18 0xa632e53949c594c7c1d9e4c67166f1959366586e4997953229d8ce719ae3287c1e33c1c72a637e4a672a9e328713dca9cf0e3319b8b163e64f0e386d932927c8dc665933978c671c6a4e33c3663785a58dc395ca58ce6e2d1c6c9a96333993caa4dc9664e5645ccb9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_8 : T1 0x38ec4590bc5c ∧ T1 0x28ec4590bc5c :=
  ⟨ck 16 0x12d30e4f18f26394786389f199c38ccc6caf8b19c787324e36c6c7c599c99632e466724f91dc8d8b8c3e8731b26f, ck 19 0x5296d0d94b4f158ce3392b4966e51af0e8c6b93713a50dac65e51f06e2c76632cad875651ac6c698c7c678d1ac9c684f8cde4cac8f20dcc785e32cf0e54d91719e50ccfc66a8791fc17628e3c3e1c99c1e3e347298c7e31638b1f1646c5e5e1c51d6b292e879c9939345ca378bc8e531b6654cfc9385b8cca3b2658f236564e2c7c6a586e3465f9532c972661e552cf0e65e0e58dc99994f1a563f0999c2f0d8f18b8d49b26bc98cc7386d1caca938c72e78ccbe4cb32c59c9ca4e54e533b198d939631acae31f875251e33947633c99954786f0da33585d92ccb23b9571a6334cf1a8cf9493c4b8cf183c67389719873c794a7c6a338373893c9e46a37f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_9 : T1 0x38044590bc5c ∧ T1 0x7208044590bc5c :=
  ⟨ck 18 0xa9ca43f313387278a762cc6398f19a2c732f918f3895999c8c78d32678f81e278f2f0b8738b4c3999e4a4e8e3e2c722cbc9693e4ab2b2a1e4cf23938d19e4b1c9f9298f2721b71f0d2ae591a738d931958dc5792caca56c2ee54c6731958d7c47a13e4879934be54a71a6563e466671c79076c276c7c6952b0da595e51a671c2f857496b2ae3259e4b7, ck 18 0x31c6971a32f16a587472b838f65326794ccb0d91e715ce529b4e51a61d19f0e5993ca89c794c7c633874e51dca4a57f0d91b8a6e1741e1cf18b2e2e530df8c8f0d94f8597269436f1a896dc8fc8b8e650ec95991e33c5a8d38ca7c538d29e8c52f327949d795326713478e2c3b372a34b1f8d334acae3296c2dc98f2a35f194b8a9d168d706e38d46f1638d517e4c4e934f0ec6546f874b86327c8cf196c95c8ba59f1a65546b91e0f32633c59c938b6ca2c795e2d21d7239646de46562c73c69a2cbb2a53c91e4d794cc8673f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_10 : T1 0xd81208044590bc5c ∧ T1 0x1a4181208044590bc5c :=
  ⟨ck 18 0x12c3b1a5c349bc51e26ce531b2c9b8cb1c6c5b1a64f72563629cc9bc9398e2e3170cee1d1c6ca5f1993863ce43dc68c9e19c3a4f28d951f90f24e9ca9558d653e3329c996562bb15b18cce3571f296273646cb82f2931f8c4e63658663de319c3958e64b347c995670e65951e33f09ce62d18f07e18f0e65e5518f2632e3bc5630dc926e4cf8a93b14b2e547c643bca379078cf1c39463e34d8caf269958ce4ab61971b64f9531cd29c6366b2929e394e499b3e34a93c99c3ab299c6f, ck 16 0x8ead544e9264cf8b1b94d43ce5172ae1cb24e64dc593c698df2989c572b8d306e26e4be332c3c1fc6a15b29a7a632339c38e1cf9431c5e5ca67896ccb1a16d9f0e3998c8ae3571aca6364cec668d34b8e78c96557394669371ca6b196f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_11 : T1 0x124181208044590bc5c ∧ T1 0x360bb190bc5c :=
  ⟨ck 18 0x2652ce079ce1cb4366c669472f8b1cc878d93c7261979e471ad28e34f0c3e173e1caca318f943cb53299bf1a8ae51e632e348ec5b199e4978d0d1c6e1ec999678973170ec95711f15a38c3e46a98d38d19b1fe2c3a95cc9a36c99646cca5b8d2e478c3b42f16b2f1a49d86b89c9329ee4729cab94b3c653631ccb2e4b14dacb64364db31b78d31539318fca8ec5946d938f28d8f88f1c86d2a7c1e1760dc7254e4fc3a3a8c8e4f29dc6723329c9e4ca4f19e533f, ck 16 0x14b27165c654672bc8d46978b23b2ae46f18e91b1cb92ca3ccf0e5872718adb932718ce531ce32d166f2389c78ca7e4596ca7293363f06e1b51a6397394745b8c639732653945b2af8c9a1db18caaf232764cb393331b18e8c70f6f93325b1a4e34b298be7c46e1d16ca49e1be286c7872e52f21e52cec1ce1d8d3c66352b33f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_12 : T1 0x6be60bb190bc5c ∧ T1 0xd8cbe60bb190bc5c :=
  ⟨ck 15 0x14b190fc365499d279386dc2da334b869d2c38e51b6e32716b462cc9f1a476f28d662b60e59e1b90f12fc2e34b94ac689e373192f91cc99b299f20f8ae5265f, ck 17 0x4aa8b0fca4ce38739236cac66f2965a533368d4678c595e1c87c5638a9ccf195278de198e7151edc69a3939349b2ca9ce30edc5939338c99cae4998dc6646e3c634ce8d4b1f8acc8b627c567139593647c6349e719964cce52ce4f2aa34a99e1746c6378cf8c748db1b1a518ee25f8cac6591b3c60f8c67c34ccba391b0ddf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_13 : T1 0x98cbe60bb190bc5c ∧ T1 0xda2b7523b190bc5c :=
  ⟨ck 19 0xdc9a259c9e31d1e3270d637c99543978cf0b89f2a64ab637138ce343a7703ca8d5e29a6cd874b1c32e1f25c5395655f21cb8785c2d8f950f285f268c9bc1e47921b47c52de1b19e2c3693fc94e33664c599c9a338cb8d5631f28c6795c2ac4de578cd28eca39c68e33c61ee5546cc3991f295a4e37c398cc6659e531b1c9a472e7169e30f18e946715c6664fc8e46f8cc6394caf14e63c99364d9467c9948bd81b726de31ac92ec8762d959c639394e4732c70ff, ck 17 0x9cc7246d83c692fc4cae346e3319e2b1b4669e13c631e38cac7c399e2d326633cac8e51e51c7bca8d86c3762e0ec9715a2b7c6994cb27931d1a67195c99e3498e5c9932bca633c1ae78b31bc2a2f85719b94ab2694fc49ca33d264b2e3c94c67e50e970ba538cadc668d45e5792a49b6716c39c99a59e31c4ef29391c659938f23a57871e4c9a8f16c68db872c67238b8e51b722d89dc58b3994ab327f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_14 : T1 0x1b19a2b7523b190bc5c ∧ T1 0x34f319a2b7523b190bc5c :=
  ⟨ck 18 0x2d16b295933391bc2e4eca64c9c2f8b3c85d0dce8d72aa5a3930b3c9d898ccf26978d23c69c998d9e331633e3332f132665e2c997950e7925c7c3264f1b2969794d64a9995c9e328e4d5c3c6f268e6479319b329ca5659e4cc37297238d2dc6564e63e52719ca993ca98e561be4d23a4ab3c8ef, ck 14 0x1470e46e4dc8f2c58e392cf28bc5a6591ae364770d963389ccb3259e1c6f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_15 : T1 0x6a84f319a2b7523b190bc5c ∧ T1 0x4a84f319a2b7523b190bc5c :=
  ⟨ck 16 0xac719c58d31dc38e570cb2ac2c78cf91ac3655c39b867319c62dc697263e462f2a3f071cb1692e794666c69e34cc19d61ec4789aa3e671965f067155b89d299c39551f8b49f, ck 17 0x12d2396372ac98bca2791b64d3c664ccc9e533589cf296351b89c4fc6a26c6d94a7871c94e1d93c533b929c33a3e15c96cb9346cc8d99c7ca398b1e170f8726365c69e526b1b8ce3296d265e523c2ecc5ca1d949b8e45ca58f185e7c61e4b3c91b4ae53329e3c4e2791d87e469c64e71932cf1947994f0b1ce358cc99a5cb8cab6467f0d8e56361c71b299c93599e4ca5ce25c5a3c33953e239c67138e349f1962b6926cae33c634679390bc9bc9992b233e51b9315c397ca91ba1e1cb0e8ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_16 : T1 0x1ad5f0b7523b190bc5c ∧ T1 0x3622d5f0b7523b190bc5c :=
  ⟨ck 14 0x31927c53633c638b8c6e3c6a4c33b631c64e5cab9324f446e39f26950e7392b1f2968c77, ck 15 0x54b474b198b93caca664ab8b456e3323c792ca65c995c62b95e463b1c68f16b24c78ef264b8cd1e18c7c727198e1d919b1de238a78cf0ce8f16363e546719c597c951e4cb296527272b91c9e2be525f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_17 : T1 0x6ba622d5f0b7523b190bc5c ∧ T1 0x4ba622d5f0b7523b190bc5c :=
  ⟨ck 19 0x129c67169ca34e5386cce51d4a9b1ae4cc6ca65ac998d97867332716795262e4f1b321cf233a3f28cd83764d199e43c726c3935e333914f2653a3c3666538cc771bca39930f931cca7296e32d24e8dca32e5794c6729e19c9c6c5962e57c66536634678b49b16952dca59b1a536c594e32ce4e4d72a64371b8b6794718f299c6e52c6659398f19a672678707cb4a378aa719c6f28d86d15c34e339cc664e631f8d32a670d2d95b1b9521dc69986f1ae2674ac6338d9c5b8cc6ca9f, ck 16 0xcc94e5c568f22c725e53930eb39471e54c3b18f0997cc7906af4e1d471b951ac8dca6386f1af261d2b1a63c78d1719a78c662f91939197c471ce3c5a58c77947271995947c59634e2f264cd92b1f0d8ce1d16bc2cb9471a726475b952b28e7950e372a9f8ccaac93a59325b0f0d6572966f18b1a78b1ca9e330d9a7cc8e958ccd0d997f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_18 : T1 0x1b99f0b7523b190bc5c ∧ T1 0x37f399f0b7523b190bc5c :=
  ⟨ck 17 0x150ecac636707a70e4af26645e325a2b2bc8f83dc1c9c364739c6c8e91de42f4a3723685acfc3549e2ca78b46672331ee1cca71b15a1bca95c68e718b9926f8c387cbc358c674765953172b2696359e52d32718bc8d9a72999724e2ce632f934c3a5ca37164ec68dc5a46e4663d28ee5271b1aaf2699329cc79550b63e0f338d33c6594ca67951758d1b78d11bc694bc9a6361e32a9f91ccc4ad3c38e3c58765ca8b629c3ca4f86c57f, ck 20 0x4b1997265b2585d2e43e3529c5663714cf8d43993c7198c9b963652be4b31a473c68dca6651fca2ca538f28de0e38f1a9e43ca3cac2c3b8acb87651b1b3c8e94e64b319f1a632ce4ab863c9e1c7c27339346e13e474d89c671f934b267194f1a58b4c667197e17307917c32ec57c5a31c33678b4716ca6971a4cb1597c2ac96e34ae296b197286fe346a4cf295a53c6a5f28d8b1ae5168cf8b23acc8ee5232e28e7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_19 : T1 0x27f399f0b7523b190bc5c ∧ T1 0xd3ef8523b190bc5c :=
  ⟨ck 18 0x14732cca6a33587595651d8acc58d95e30ac7f25952e350f9394c5a3646ec7199b89ccc53c724b98f27972599318f8cd2a9c6791a6c7870ec5c59378b516c93b13a729c64e4f92aac663719cb266e5318ce372a4cdc96362f1bc23e539623718e79263c551e5ca64c9b87f21e662d64782f0ec78d1b4669671a728ad96471c7ca983c7f, ck 19 0x94cec64593c9f19392e350e1b671ac6e35934f072b6595711e25d2795268d9c58d6579257296c3a7c6a1a2f0e78712e3c726b94ae4d1d3293947277251b3ca4ca3e32d695ca5319d8df1a358b29cc7232ee47467264f16e1c5e5315a571ca78d471723f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_20 : T1 0x32ead93ef8523b190bc5c ∧ T1 0x22ead93ef8523b190bc5c :=
  ⟨ck 11 0x718dc63694673c38e38b19d1a5bc9932790f2cf198cc4f1e28ee32ca6c99cf, ck 20 0x150d38af2cab233c665499e529978d32b28f2e38ca1f25632be46c71b1c64b9f256395594cc3937867257c665a93972994cb92b2e46759c96961b5950ecb22b78c3b147f2998ce5267496ca36e32e54e29715c8e8ce2f953267268b8d47c6658d61b3c69986c6d95928e725e1d2b78d2a9c38b36573867259717247a5970cec621e5763c3938d3b8cc699a34ae4f1866c69c67931be349d2938d61dcab238e51c6cfc5928ec1b1e4d932a79332713bca8cde42e8e2f2a5c978d471c65cc33963978cb13ca47958ac9e345f162ccb8cfc8d6924dae1c36e299c97216e79331b21f19c78b263c2cab9c4e95f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_21 : T1 0x12d93ef8523b190bc5c ∧ T1 0x1b9d30f8523b190bc5c :=
  ⟨ck 22 0x27294b7119e53d252787936358e30ce4d93e31c8e71ae4718e392cd8b591bca8de34728761c7ca643e365711bb92a366371cc38d9714e66631cdc9a4b38cb33c8ce64e8cb267932ae2c6e19cf24cce662762d2663936787499cc33e4b2ca7c6a63526571e52a4e3c6e0cf18e73e5149e470dbc62b278a97caa4f0ce58cce2c6e470f8743a65c63f8d19363ca32ec1e6c333a1d2f9531caa8d63937246763951bc31e32e3c6948f8ad89b2364cabc47fc399a4d26e4c6b1e333931cc725b8971a971c8e66c2e71a55e0bb0d62b8bcb0f8b34ac2b5654cb2ce1b2b7238e714d8c6e1cc9d8a7718da58d35e30ae5689bc1d93c3a3370b8b9f, ck 16 0x11cacc59952c9cb8d168fc9638d64b1b94b30db94a78cc559ce4ac635cc698de52c5b2617721f8b139718d37ca86b4cc6a794cb8c39c7ca39323e1c3d1e316cc58f8d278387c4abc15ce5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_22 : T1 0x37939d30f8523b190bc5c ∧ T1 0x27939d30f8523b190bc5c :=
  ⟨ck 17 0xb49c634b2bc69c392d93279728678d31e8b49b323625f391b2c38c79d946c6e4ca29dca1c3e4dca29fc9333196c1d8fa554b261fca6658cb949e31b279474ca9b8cd3328cdc994fc565654e33872e34e1938e1d92f0d8f8b147c3af, ck 20 0x97164ae7259965c964cd947caa55634d0d8d6c8e5879e54acb94b4c99634f8bc6a538cd59561d5ca8b4cc672cc965b2659e46cae4a9f2638d1e19ca963786e658c63b327c98c74b0db18de2c7439e31dc586e64e47899393ca63a95c558758cadc634e5ca678d1cb345a78c6ab2b1a33c99c0be2e51f9332746c6595a279ca1e2d4a5b26cab8d6465ce52f2a994e2d72651e34d92ccb94c793e34d41b2b872e634f0e2cd97268c3e1c793ca1d9e31c5d329638b1b637265371a65473f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_23 : T1 0x373a3130f8523b190bc5c ∧ T1 0x6b673a3130f8523b190bc5c :=
  ⟨ck 17 0xacd32634e471dc86719e72a51eb0e8c36789da24c678f8c63a6761a43bc6e43386e6f0c78727a30e4d9e263c3e3393166391dc995962d17c659595f02ecc3875c2d625cce59e552664e4ce7191be2c63c5e1b30d8f319f, ck 20 0x398f2caaa5706d8b61c761d58e31c70ef2a4cce1acc9b94ccacf2866e4d4ab1b2e53391a27ca3c38f1ca693a2de3549968e333664d33c96671992e7196994e550d6d1b38e2d4fc6a98c5e238d4f3872b91d479529c6c672593c98b595c56b92cc63986e4d2f295723bc6478d4959c3a637930d3c933722d871f164cbc62ae2ccbe3196c33292ff0670bc3b8d62ce4a67170be1c2ece31f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_24 : T1 0x4b673a3130f8523b190bc5c ∧ T1 0x38223130f8523b190bc5c :=
  ⟨ck 17 0x4b17196c90f7264e346d8b8958dd478b1b3c531e63634358e72b2f059e1d8b0da35ce4ac6c6f21e5626ce4a319f1a78d271c64b8d29578c9f23953e2cc693f1595962279c363ca56e4ca746369e4a9cb8ca728ae2b72726624e5731ec4d4b3971965a694b391d6528b75f, ck 19 0x3519c36370ceb1a563338ab31ba4cc47953b0e8fca2e8ce25e46919f19721e565c36954ae4b4c9a6978d1d8d2c6b1c9f8c6d18795b949ca635c664d99c638b62cd3ca647694f071e1c9e47f296398a56d8b0e27865f84d64d71d07392e1bf0e36529c6c6934de46ca383b1e3d11f2a876868f2959ce4accbf164d2c594727e52d32723c936538f1a4766ca9652e4ccd28bb29e332c792a71d1e52d29cb28e8de255cdc83cb9c56362cc71a532f1a5b1af162c68f631670dca35b0bbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1_50 : T1 0x28223130f8523b190bc5c :=
  ck 21 0x74671c4ea0ed8d63319b643c2f292b715f1a368cc790f1f16871e29c729794695c1f8af0d2672ce8d2ce1e47329c8d33ca62d8d4f1999392cad4b2f11e72328b33d8ca6c9cc2b7954a1f8713d8651f3273c598738d8d2b94a751f931a3c8bac38cb94e33c94b3a954637327e46cc665459c59ec2d92acab1792594dc78ab2f1a62f06cb3256c64e63c6ae52478f3386cbc91791c69738b13a794acf934cc99d3486db0e32e38671714ac6bf09b1b86c937266365e4ce2a70ea372664d87e44b653316f2692d8ca56e32ab9499573c5994791746794d8b7f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed1 : ClosedState 218 (red1, blue1) :=
(br 92 (br 94 q1_0.1 (br 82 q1_0.2 q1_1.1)) (br 94 (br 72 q1_1.2 (br 82 (br 104 q1_2.1 (br 128 q1_2.2 (br 136 q1_3.1 q1_3.2))) (br 132 q1_4.1 (br 142 (br 50 q1_4.2 (br 38 q1_5.1 q1_5.2)) (br 52 q1_6.1 (br 32 q1_6.2 (br 162 q1_7.1 q1_7.2))))))) (br 100 (br 136 (br 142 q1_8.1 q1_8.2) (br 128 q1_9.1 (br 144 q1_9.2 (br 96 q1_10.1 (br 72 q1_10.2 q1_11.1))))) (br 118 (br 96 q1_11.2 (br 95 q1_12.1 (br 99 q1_12.2 q1_13.1))) (br 82 (br 91 (br 104 q1_13.2 (br 99 q1_14.1 (br 79 q1_14.2 (br 84 q1_15.1 q1_15.2)))) (br 124 (br 90 q1_16.1 (br 98 q1_16.2 (br 93 q1_17.1 q1_17.2))) (br 115 q1_18.1 (br 127 q1_18.2 q1_19.1)))) (br 124 (br 79 q1_19.2 (br 91 (br 46 q1_20.1 q1_20.2) q1_21.1)) (br 76 (br 115 q1_21.2 (br 121 q1_22.1 q1_22.2)) (br 70 (br 115 q1_23.1 (br 91 q1_23.2 q1_24.1)) (br 130 q1_24.2 s1_50)))))))))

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

private abbrev T2 (z : Nat) := C (follow 10 (red2, blue2) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_0 : T2 0xd7a7f2c ∧ T2 0x1b217a7f2c :=
  ⟨ck 15 0x268d9391bc9a70f25938cd83cc997ca94ae471e3336272c5637259c963e472c3c6678ab2bc36354a9b1967268cdb2578b2d86b3c399346633725b8c3ca35cf, ck 16 0x32b4989f2629d0cfc68d25e4cc6732a5b29978751694f46958e38e784ec9995b30d965c599cabc685b331a9931be5523b199ce4d1c6ce4acaa8d98d7268cfc93265a3c3a729c696587e34729b1719b11be53193c725959479f22e64ac651f27871c68d9339c63964d978cb1563c9399c99393c99958a746f8d19395f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_1 : T2 0x13217a7f2c ∧ T2 0x1ac4f47f2c :=
  ⟨ck 18 0xd55169acaac568d98d0ee165ca78b52c64cf1a8f2678ccc47ca9a8f19661d953c62e35c9a5463c98f8c53cb8d4ce239c3a5f2389cb8d299728ee1b195cac7e1b31c1e4d3ca659465b361cf0d297278b1e4c99cb8c7c99652e3a0e5ca3788d9cc999c7e2a635cc518bb8cb392ccae4cb4b1bc39333ca98d8ce2792d1e1715b1b8ad138df0e4673653e4b456c64e43732b9326cae167c991e2ce0e7279c9987932e64b315a7f, ck 19 0xd2728bc8b394b63c658c789e3346b31a94e4cf9265469c8f8c7718e3e34d25c96c999c478d3e4b1d298d3c7078b1f32a3713a63499cf29394e7c99963478cc5e31d466e46d38c5b1a4df1594d385b271b152e63e51d1c4e5c6e1a726c3b9233a3724ec6a49cfc45e54b28f92a9f0e8d8ccce26cae4b1b071e79326cb8c6a62de54e12e9c9b06ce7159f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_2 : T2 0x3502c4f47f2c ∧ T2 0x2502c4f47f2c :=
  ⟨ck 14 0x12c3b0e1bc8b90f49672a7c9964d28ecb1479b8d1a5cb1a4f2634d6792cc99f1946791393a77, ck 20 0x18d2cf05e472e51e3326719339f1aa6426f297632b27c8d8d16d178b70e327a2f06d9347078f8dc9338c72ca95cb94b2b2b92aca4d8aa8af383aca5726f28ccab945a793c566714e47352b92a99cbe51a724b8bc718d5a44f8f1b235964c9635ce332abc94cce1b1e49ccb0ee2b62cac967264e4cf1e33389cac6e29951d87c338cf18bc6a37c65618f2cc36e331b25963719795519cb0e7e52d164e94d2a2fc9a8cb938d2795495b139e2accaf230b69e4732ae632c6fc8d1e31c7195c64bc8799524bbc6394e38c6cb1ac8b792b0b393f8d2cc5a46cdca2dc9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_3 : T2 0x1a08f47f2c ∧ T2 0x66d43208f47f2c :=
  ⟨ck 21 0x12353c72339591f1990f394d71a1a725bc8ce4b1b29a6c338e1f28e9ca42cdb92b8674f950ae719e32a565c6c6e46c59cf1a4a3967876331b328bc1dc39b18d32e4e5499be4b13719c87a372a4cb2b92974bc6994d25e3269d1b8cde1b32339728e5654e4e38f9472c69ca6342f8ce33c3986e3f26559456ccab191be0f253c72658d95e31b312f268da55e16719e534478e393f24d199c78d269c2c678d4f8b16c38f3165a7154de34997161f9527076395b298dc3996363f, ck 16 0x14a716b269c1e71479651db4953966135c3a93b0db8c64768af0ef1236e31e8b31a3a49b38c7c9947c661b62d919cc9be2ad231e72936c31539738f2943e51de139ca9caf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_4 : T2 0x46d43208f47f2c ∧ T2 0x243208f47f2c :=
  ⟨ck 21 0xccc8d9cb293617938cb95932b2a6a7c32c66978728e7c2b5a85dc6a5c4e56635c32b2596976274b1a5a7929a72e26d1e4c6c3581f38f19391b8d4e16cca4fc8d8d9473327386b159cf945998c78cce7187170cde63c39ca32ce2764de170b8c792e53272a9f2a64d8cdc392cde1c370f31993c9b18e3994e4c66c69633f262e58c7193e32c9b1f385d4aab2363726f235934b91d23b19e2a56794b32ca59964b327c9395ac3b9316c9ca2e5956395ca4b2365ce163d9326f2725568c36cfc68e33651b0db8734c6a3c26ba51f9493d29871e317387c8d8f90e47c363732b8c745b2a967328c9cb47945f296619c72e467317f, ck 18 0x1c68e47658ac9f0787686f28ac723792d53ca54e2589f2661be1d498f871a655c2ece4c699664d3c1e52e2cfca634e4b265cb943f0e94e52378d09c9f262aa49b9f194e516e5e4b264e52b2f2a8e326f2a52678c6cf0b6661b9e52c697292f2b28e4ad93e2d1b2963597158e331ce14d72547b178cac5f299948f169c7963296c78b463b3c50bc3e34ae4e532733e3463ca2ce56635722794570e793f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_5 : T2 0x19fd7a602c ∧ T2 0x33b1fd7a602c :=
  ⟨ck 19 0x516a1c6d8d1cdc8cb630e6cf29c37195187c66c78cc4dc66652f196794f296362d958ad1b236c9b9469ca6c789ca73299c9e52cd0ec67262e53563c68dc587b14e97929c9c671a3a3718e363c656365e33194cb93c3ca665c38e51f1f18d92d8792d319ce42cb9c6e31c6c599e0f1ca6c372638be349670e712e65f1a931d8ce334b8c9e364c5c2f19e2b12f26788dc6a4e5c67286e2cab8cf89a71672caa359e52a9c3a9a71c9678c72a5f, ck 21 0x3ca69b2338f07b0b2c3e13cb9561964b93c635ce4b49b18d9e5328e93c8e72723ac78f2a6395479526ca6e54cab1b1c7271678cab0f15946f162cdc6586b29b92673b292cb26e4cf191ce4e57c66562d49b328e7158cf946c659e4cac6ca5e14f2b8d4d1993633ca4e5663c64b5a38c73395678c565c6c4b9b1a98dc8d69c49de4d1c5ca32e9c9a71546e7239f239946327c34e95e1993c3947c9626be31b94a371593c9a67c5698cce4ccb954c3ab16c8c79e5498f2a7261e61cf851f4a37c663691c5e45b0e3ce269cb21d9e3319ca5c794b3265b1aa72c8738d95839d874f92acc3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_6 : T2 0x23b1fd7a602c ∧ T2 0x1a917a602c :=
  ⟨ck 19 0x4e729a370b1d8d38f18cf2599ca4a7394c65c5e52658fc9586b2365e16e48cecce50f195c9655e26ca722c6cec8cae4e78d1c94d5953ca932e724fc58b33932b8d4cb1b9325b19c58be1730f2ca63c3963ca987916e1ce4f1699664cb93c9613d2e4d2e1c372f2aa9527875273871be2ca3a71994e552b95c63672a4e34e4c72b8c6b173950f1f2564563729c571665e1caca6ca99e5271f2a9654e34e32ca719e52f83cc539c665634c671978cf22e3299cb916cc7c46f138b3924fe318dc5949cf23633ca546e49e4f28b89e55866e5f, ck 21 0x254d8f139c23ca56cb8a6c68ec6e2f235991bc1ca9e31c5c51e3b0b8f8cb62b1e4a3c7299b88d0f70e9368af295c1d8d9f196516786a7a54d19e2d23731a9e4d4cd1a99c658e4e7269968b70ce1ce1ce2acbf0e95198bb326e471ca9c6e532cb39313a476c628dce58cf078d937948d398c5f25a8cb978c72a6472f18e1c792b8ca571f0d878f2968763339c4be34c875954e17caa55325e8f1a29d87b1a62745b9394afc1d186cd197631b4787c668d395709c3e550f1e274e3c62f9475169a8b19bc66966537873196c3726564b724cb6e3272c5670e92dca93650e3cc7267f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_7 : T2 0x6f5582917a602c ∧ T2 0xca8f5582917a602c :=
  ⟨ck 15 0x139ca346e33cb0e1dc668b3394d3293e45d23b8cc9a953c9e51b1671f28e3332cb277114cf24d37951c59ce4a9c9b62d18e68b39dc68c6e562c3713ac999e29cac6cb8c879f, ck 16 0x2ca66726599c9b2568b61c3d8a98f2a1dc4dc7926c8fc68b4a9e25b1abc6a64e4c687654f876456d2938de1cb31965339f21e31c959791c719ae29cc678716e43a2cf26933c965c4e696653394e3e32563c9a358c7729726571919f94d18f28dc5b265958cf1a958e3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_8 : T2 0x19a0a8f5582917a602c ∧ T2 0x3981a0a8f5582917a602c :=
  ⟨ck 19 0x346719a4ca3c3476559c9a793a34ac6cb31f0d1f1958b2c7925c62bb89c3c6749a594d4e1d783cbc6316c7950f292e59e33594c99c4e4f199f, ck 17 0x5326cacc8ce39271bcaa3931cc2f2e51672365c5ac667c38d9326e5330d963e4c99732bca9472b939261f2acc3e43994d397322e7ca2cd8b8d338c39e49ce22f0b74c94e2ce32c6f2a3933e2cb0f1b0ce32f266633932e1d86f262b3394a73c3995e0ea33c69c98e7266543e56336794ca718e62bc8d8dc36954e2cbf0b91d93951598f85c5b872a31e4dc8cae1de45a71b0e1e792b18c72bca378d2c8f18e5670e333c4c739589c7c4e6658b4e51ac6e2cc6e3330dc995939f21d8d2a6e333c55329cae1b8d94ad2bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_9 : T2 0x2981a0a8f5582917a602c ∧ T2 0x698582917a602c :=
  ⟨ck 17 0x1352b1ac8f299538d31b31a53f14e319ce58cc6b93136dc4765258f253c5e3332673ca598d31ca378c663972a3e193729c99f252b964e586d2e5321f2a69e346ca5b19a32b637929cc672363c539726664e54b3c5991d1e361e54af1995378971b23a7278caac6c65658c8df18e4e34cf14c6e71a4d87723a34e1cce499cf0b5393178727c65961c9df, ck 20 0x99992d71aa51e3c259957c2c731b164761f2e54997b0e32acd2ab8e8cc6e3455af0b3261f1c5e4e2d3196663f18e36558b2f15a2c3a3c43794acf265cb647318745bb198cb265e2d26e52f2939531b95e4c8a54deca966469e4b8d3c58d630b3e78c6a5d0e66c8e8acb952fc6169e2c6cb1b8ce472c9b8c8f1c698d86ce365e4695cb2b158e72179873e46632f18d9874d728d623f18c7b9458dc5c1dc5a632ae197386c7c92716678cae532fc4b46e1a58d46f15672b8d319cb0cf13e24f4aa77⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_10 : T2 0x498582917a602c ∧ T2 0x368a0cd0602c :=
  ⟨ck 19 0x531c6c6654a5cad8bca92b958bc38e4cb8a9dc966548e78c8ae378636e32b19731616d3e472c3ca6691787390d9f2633c6bc5998d6538cc3b2e4d31999c998c6e72a98ccd8b1ce51f8c712d8dc694e2f195957932c99c6993cb198c7c6654e4e0d96c4cec3657e31a8b1b96330f2a3c3397ca65499f2a4cae3533c66271ce2c792cb650f1cc5339363723b8b2c9f8b2d198d29f0e593438ec5b8bc6a5591d2637ca8e34b91b619f0b6398c33aad943b331c6a51b794ad166b0e61e1ad1e51af929c3971f8c731a5c6a6d29692cc6d26789c1f3c338793932a734670da8de0aff, ck 14 0x14cb28d2e532af32c38c5e316e52e4ad8377294ae595363193e2995c65e269632bdc1b94d8b1765625c693cf254e6194e34e2f8d0f2ae1b1cb364f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_11 : T2 0x6f068a0cd0602c ∧ T2 0xd60f068a0cd0602c :=
  ⟨ck 17 0x16cab1c878a728de1f0ace4a72b11cee5372662b1ae3272e41cf89cd2bc695633661cb64c3b23b2e48ecc3636e546ab3329b196370d66e1c6373722d89c764ce32c78b470f92ab2b134ef, ck 16 0x55271499e51b9438f1e54a363f24e5931c393789b51cb18e9a7953c68e32785d31cd2e316cacaf14d8c7961b953477198e5943b2e31d19f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_12 : T2 0x1c0160f068a0cd0602c ∧ T2 0x140160f068a0cd0602c :=
  ⟨ck 19 0xad2b326938c3b49f0d98728e76331f238e634b3c35364cd8a957c95c62e563613cb2c394b4f913b1c199cd9c569783b07e14739c8e6d931abc91d8d2c9a5c6792b14dc8e1ee32c78ac3953c8e367c2e61b2d8e534678c9b1e2d0ab395f, ck 17 0x4f1b3199c6aa3c965c9594e4d192f8dc98cb19e6c61cd4a678d3638c96c9a5719c994e378a9632b718f2b2a9718d94dc8b6598e51e2d35c692b6398cb633f2631793364b2cace4b3654668c791c5bc65c9b92748d64f0ea63e2cccc6594c93794cb64f94d18e6c66b0ea3e32c71b19ca933932e472739316ce4d1378ccc9bc996472e5358c3c4fca1e91b394732e42f4378a725bca5364733927e332ca478f1a6c999c96709d8cccb3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_13 : T2 0x6d13b20cd0602c ∧ T2 0xc80d13b20cd0602c :=
  ⟨ck 19 0x4cc6c61b671a5199c678d95589b31f264e51c79465ca658ccf2999c9f1a946a5726b319593e52ca7872ab95534718ae52e2dc1eac31e633e2c728d8fc638ce1c671e386cc9c1b8cfc952e5952794b2c9a99ce34b329995731b8dc98ab98ce342dc77, ck 17 0x2d315d0b715335951e62a99d2af236392b49e2d549e4a6c93dc6a538d649c5ce2d91c670d99f28ce6594e594cce34cb31596378a8b62d978c5c3a53e2c4ce73268b365a5724b8ec656333bc9936199ccac9399c8de4d4b1e473239c95f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_14 : T2 0x1ac080d13b20cd0602c ∧ T2 0x12c080d13b20cd0602c :=
  ⟨ck 20 0xd2b4a8ba8d2d17319c998b3b91a6ca5c671995955caa9e334a674b932ec334b2caa78732b95c96319ce55328e8d64bc9e3533278d19c6957c66469790ecb23e16565a727655c96293d8d38b39329663c3a4cce33c98d97264f92cc8db2c6729f, ck 20 0xdc9c6709d71a8b8ce3469f24792ce31af12e4b64d363c6a2e3169d195b89c36c65e52d173131c7e31cdc9983cccc66695c8dcb8b2d2b338ccd0e9718e738673298dc2d62be4722dcaca4c7995ca56678cc72a2f263b0b4783cc67c478ce2f8a89f0e3c9b23933919e5c6391a78747873231e7f1a17871ac718e2f94c3e3549c72ac64d1f28e715662cd8d1f9516731a1bc1d8b1d89b98cc7c638ce5389b8c63c6f92b0f119e1bca63f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_15 : T2 0xda27a3b20cd0602c ∧ T2 0x1bc1a27a3b20cd0602c :=
  ⟨ck 15 0x2b30ce4f294b38b91f271989e2d98c99dc98ce2e9345e5706d8b394978cb92c9a53ce1ca65c68d5c38db197c696961e46798cd92cccb94749bc699964b634e3649c9b226d8df, ck 16 0x7272a31b384f26e3c36931e1c59f0d39584e749e31cb7131396c5c338d9712b8b1d8bb24ce4e2b385de352cd2c666718b386e3ca96678d4715c73c58b8acb92668f18f1b8b319c6c5e318e7172f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_16 : T2 0x3583c1a27a3b20cd0602c ∧ T2 0x700583c1a27a3b20cd0602c :=
  ⟨ck 15 0x3c9c595871c78b49a8f85c678f2549e852e3c9b934785cb2667c961d938ce46ce332cb18ce3b89c5c719cc63a3f0e3661cd25e34c5d2e714738cacc7932f, ck 20 0x12c971929f2996c93598d938d2996794b23e4caacb8b4f2961e33721d63c3a3657138b0d99e1c63e4332f8732b2b8b1cb1991f19696556533c94b8ce2731e53c637198e78c5c9a56c7c958b196c5b91b8d25b1866ce3c645cae33e351730ce397266654a78cbc631b99e3549c6a1d94d9e1b0c3b95f158378ccca78ac9c399c8e9cae2d15f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_17 : T2 0x500583c1a27a3b20cd0602c ∧ T2 0x1b450c7a3b20cd0602c :=
  ⟨ck 18 0x10e71ca70d87472ad8d3c728e9948e739c2d878b593caac992ccaa9c47655c9c59e47199b26391e72699a32f870eb899e46a6732c4e718d9931b58e54719f1a338c7637238daf0e58e54b8c723c698bc6a792c95971e318f2a86d38765c954e38e725a65785b1678cd329a92736672a668ce3934ae52c5e2cb3c664cd912e5e3934cf256563633b8d2a39c6878cae3c6499acb3c3a8aaf2366531b29c7155bc5532719e5931df, ck 14 0x3334649b9371936632b2672f0ab92727c89c9d1ab99c8d8cb33c1d8e4d32b19c5f138aca9e45f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_18 : T2 0x3783450c7a3b20cd0602c ∧ T2 0x2783450c7a3b20cd0602c :=
  ⟨ck 14 0x330da372653298f0b3b9c95271ab391cb2adc3932e4678d364d635c9964b92ce4cf, ck 19 0x31cc4ce5393652b4acf16a64f298b8e52c6c995ce3271b25670ee54719bca38d2a654d955c9ae51b5328e792c3b1aa359c6a9363e2d28d9caa4f295c997119d8f2325ae4cce359c6a9786d133954f0d9c38d962e273f2934b9584f6530f329987e51d2e9318dca7929c6a8dc986c6cadc8b61e70e5c95995e330f23634e332555d91bc564cf2938c99cb8de4cc69a4ce7296437874b70d8747943ce5c8c792d87193ca7c58d46e34764d1b2ca9bf296295e466c794ace4971958cb927ca6656c5998de17391791b1b2958cd3c95ca2ce3278a53e4cb91e70d0fc2cb93e28c97171f131e11bb2f160f2978f0e54e3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_19 : T2 0x90c7a3b20cd0602c ∧ T2 0x34c9b0d0602c :=
  ⟨ck 18 0x732529e36273c8764ce595960f32763496cb296f0e39719654563cae3670729b6655960de19dc87655995471394f8b59472b1786ca55789c6d152bc5b0e5938f93495cb14e33c630f38d31b1a1e738d2d1a5e48dc98cf70e96631e333178b2f24ae52e325673c68a73964f8accac99395386b3cc8ae38cf0cc794e48f8cb4b65f, ck 20 0x1346593631cf2a1ceb2670e63939672c53994ce52ca4f94a5c94f952a1f0ec4b8f258cf8b0b595c71794b1c56cb255932e332a8d78c98dc66e51c70ee35272c33b1f22d4e49a6cb2569e54f238d1a672e4f9270e6c9b0d33398738cd23fc69948aca71ce1f2e59651d272c638b1fc58c65b88d87e1d44d951bc2c58f6f0ae38764ce48d8caecf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_20 : T2 0xe62b04c9b0d0602c ∧ T2 0xa62b04c9b0d0602c :=
  ⟨ck 19 0x116cb0b39959167c4b364e5634ca8f2e46c72abc9592d1e171bc6636516c78cd91dc9239c6b2cab8d2ac6ae319c7158dbc364b398d8d1d3952b1747c69931e4d272978b51b8d23959e3324e38f19caa57ca3a2d2e48f1991dca6936cc65594de16333c878af2a5959333c58e3b954cacb2b263e5456c3d2959c6692c7f1936329ca795633299ce1e4371a3959e19637163ca38cade5326b1cc6ca53967168b45be518d8a71a7971a6670ce2b631f0e4df, ck 18 0xc2e62e3653299594fa4b63592ac5b7265630ee4e43e1f26658e476586cb27298d2e3558ca77934b11e857394dc9a634b89b92f8d315c8e4b93316bc9cae07c7265931e3934939cf1a664f8c8b1e8f1ac97296a335a4c8f632a7c2a5b94cce471dc96345e4ab932a3b3c6a2ca7237933bca8ce4a70e37435e46993ca596653c2b6635e5529c4bb1c62d971a989e54f28766553e4a9362b19e34a9d19d86cccac96dc98b94b8b1b0fc96471e4e31b79551a59a52655cf28e4cf0e8b9627328dc7ca9638d19e166b1a4ef2a1e8d349a6d3839c9cae2d1ac667f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_21 : T2 0x4b04c9b0d0602c ∧ T2 0x6a12e1b0d0602c :=
  ⟨ck 15 0x326591b28d8f0ec69716637191e2cd8d58f930f195f199583b29b2b22b8d4de1ca538b3e346a338678e2caca4f8d2af86c9c86e72332b0f83b31978b7298c319e5f1938cb394a535cb2abf, ck 21 0x32729b31672389da5ca65c467196e358b2cc9e0ba34e5c71a655f2362b21e6e34ab1e276523714e33c67289d97919caac99971658e272d958673e296d26c6a9639c8d92e7136933b2a652a9556578b67264d2ea516c5b8cd31f1958ce398d7ca8cb1c965c98f8ac9d2ab16933e4c369c965f250dcae3592c36c5a48f0e7e2a372c35a2d58c6b1b3cca568b8d278d0ee33e26c571c991e4c6ca3f8ca692e2c7e12783b5924d649f8de50eb2728dc8d3c69f1631e62719e5169c972a92dc368697c9a1ce3e32732a38d873c69c92e8be35458f870bc669ca66a1b865cc4ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_22 : T2 0xd50a12e1b0d0602c ∧ T2 0x34cac150a12e1b0d0602c :=
  ⟨ck 18 0x2c64f299b164b95721cb8c95e271ac3b0b9a265da53e486f1363713bc2b3638c36ca3972678d5519a8b371879546b2a7c9362b1b794711b8d2f159933f28d4a99349bc1ae1be07c66ae318e7c87338d259e47433278cc9f18a65be1762f24d48db632cc2b68f1e351364f1c32bc9962e1d1e345f0cce6592996e4cbc61e44f18b71a5933e1de3525d163c3617863d631abf, ck 14 0x13b14e8adc558ace1d58b31722d67c9362e3319d8b2633f16392e2a65e15c71c8b8d2fc661e91c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_23 : T2 0x6384cac150a12e1b0d0602c ∧ T2 0x4384cac150a12e1b0d0602c :=
  ⟨ck 16 0x3286cb29639591cd7c986cadb195916b1e4b4d21d964f2631f8a71c69c9a4ee14f1af239338c9e332337259e0ece32cc8e59c71ae43c645cdc5691d971a563632e5e4cb23b256e52c993b2994f2c8e361de4c6c96994cb8dc8e49d99ca72a3999f, ck 17 0xb343994f28a99ce527c98d0be273278cb0f26a7256795327298c7c6572985d8d1dc3658cac5bc95394ce7ca665a5172ca1bc962bd8d4b16e2d45b95332659bc68b8d2365c7932e352a8d9635cae31cb0dc3a570f264e47329fc994b8ca6cab954a46cbc932e5ca964cd873278cdca8ad1e4c5749b24e1d635e4cca7e2c7272a4c78ce5c1e4ccbb0e61db1a91e1e348e7e54c3662c716e2d9456f2a946e2b1b25e4b0e99d92cf139859c6794e5348ef94b0e58ae4d1b38cca6bc36586978c6c78cc9c96f2626b2e4c4b738ccc9bc56653f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_24 : T2 0x12c150a12e1b0d0602c ∧ T2 0x6982e1b0d0602c :=
  ⟨ck 18 0x15350739273c3656570a738d23b258673b8b239ca5656372e323c87c69f198b1d95298cf2ca4a53d26e56578c99c3c38ce1c73f22e172e0f438f91b24db1639a3e4cc67493993c63c6531adc49c6c9e496cc78387e164ab3f1a364ac67951e24f89b1be49c361caf0e3964c713c597949d16be543cc5961e345bc3478c719d8c792571f238ce4b32e0d72c6c69e2cc638f0e71aa35b26f0d1e51d8cd970d8c762d85cd7945718f22f253c56a560f29e3263c8cb8f8c9970ec3a3e354563ca93f26659932ce1d90d39c5c669f0e58ce564c3ba2d2f24ce3263ca727f, ck 18 0x1c672968d453a65ce0f4c7ca19d4e52732c638b4e33f01f2d94a33c5b89c3b0f83a70d9658dc8ea7ca6631b932c5c6ce4e2c5c9c4e2e1c7e15c96c9c3932ee54c6991e34ad8cb5f06e3584e3970d8d6391b64caaf0e51f2562d63e34b26721bc6a38e5c3a4df0ac6970d98be4c7078d6333721e38c6f18b43792f898f15c64da35c38cc7c986f95531c6c3a8d62f1478ce58cf0e358bc8e3633e298b31dccc5596571a9ca66639721e586c67c68b1e947f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_25 : T2 0x190560982e1b0d0602c ∧ T2 0x110560982e1b0d0602c :=
  ⟨ck 17 0x29ca6ca35946762772631d9394d19f2a9591c78d4bc618f158b63a1f8b0d6627e51ca6372b0e4e49e3c667c8c2f94571b2958f8b171594e537c587199e1a9e2728d9531f1a5ca593179329fc317951a71e2a6e439d8b4c371a8e72568e4cf9270e7319c696538d7949575195b24b8d3f, ck 18 0xae99711b2e39496ce19d2b8c71a9c37294ec568af2964f24e4e656e1b18e47c94d8f0d839caf13615d193788dbc6591f2564b4795386f89899f253a726634f9194f196f262e64cb865670e6ce3271963718e3e32a561cf136b26698b338c7894f26bc5a1e99651e318de1d4996c68d8afe49cb25cc395a37198ce2399cda1d3c94b9561cd9463763629ccbe2c8a3e4cbc559951f0e26e2df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_52 : T2 0x960982e1b0d0602c :=
  ck 14 0x4d1a64d2f296ca626d8ccc783f2a64747c964d42b9c63785a58d1e4f299671a65172b94cdbc98b330e1cf1a1f1e1d25594785ec51e1c4d7f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed2 : ClosedState 218 (red2, blue2) :=
(br 44 (br 63 (br 94 q2_0.1 (br 100 q2_0.2 q2_1.1)) (br 61 (br 88 q2_1.2 (br 80 q2_2.1 q2_2.2)) (br 65 q2_3.1 (br 67 (br 54 q2_3.2 q2_4.1) q2_4.2)))) (br 48 (br 94 (br 63 q2_5.1 (br 59 q2_5.2 q2_6.1)) (br 82 q2_6.2 (br 88 (br 122 q2_7.1 (br 42 q2_7.2 (br 52 q2_8.1 (br 152 q2_8.2 q2_9.1)))) (br 76 q2_9.2 q2_10.1)))) (br 52 (br 65 (br 104 q2_10.2 (br 120 q2_11.1 (br 88 q2_11.2 (br 128 q2_12.1 q2_12.2)))) (br 59 (br 104 q2_13.1 (br 32 q2_13.2 (br 88 q2_14.1 q2_14.2))) (br 61 (br 104 q2_15.1 (br 120 q2_15.2 (br 88 q2_16.1 (br 128 q2_16.2 q2_17.1)))) (br 67 (br 104 q2_17.2 (br 120 q2_18.1 q2_18.2)) q2_19.1)))) (br 54 (br 76 q2_19.2 (br 88 (br 152 q2_20.1 q2_20.2) q2_21.1)) (br 46 (br 80 q2_21.2 (br 84 q2_22.1 (br 88 (br 76 q2_22.2 (br 28 q2_23.1 q2_23.2)) q2_24.1))) (br 76 q2_24.2 (br 88 (br 32 q2_25.1 q2_25.2) s2_52)))))))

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

private abbrev T3 (z : Nat) := C (follow 6 (red3, blue3) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_0 : T3 0x68b34 ∧ T3 0xd0c8b34 :=
  ⟨ck 24 0xd2728e97265b15a35719a1e49b18f1f2a8d39586dc4ec61d874ca978b4ca8b71d931a56564b38b2b2c58758f8c6c7264e7278b3c8e5c2ee4a9658ce558f0cbb278c6c9c5c63ca7ca965631c6e16724e4d9c652ce37c8e2e1c5b078b71994cc9b3e5464e39c36723338d8de498b4e515f1598f2a8d99e52538e3c9b0d9f1565a4c70d9c995e233971a38f2786d28b70ae33ca98e3e0e70c3e70e5b915cc6788cf19c71396f119d0cf239c6561f8b4c5c1dc97945ac554b856d2f28ce46cb995e52a631ce2e4c6f18cb1e2de4cc39cb1538bf154a671b25331b9794a7295ae52b3258e72a96571a6d8ca726554c6e5c3c8e8778ca699634aac7871af1633f, ck 20 0x4d3252c73635c66c6517a36362b1d21dcc5bc3a34e651b29b28d64f89b3392974cac5b0fc4d96c692ce338c61bc671a5698e25d0f19f8713671998f2995a34e7868ab87b193c6c16be4725c66729f18b1a625be2c6589cf15a634e5c87e46c865c7ca70ec95f2a346792ca3973951cb8367298cccf23a4b32978f1a954f1591d1c3e32f91b29ca5724d94b9323cb711b394ce2f91d2c39c6f0e2b8d654c789c792d649d899d2b49c693963e31b2c995c91ee4c70b9671a34c78cdc634ee0bc2e72a619cd8c5f86ccc5659546e278771667c1e1ce8cb238f8d348bc9a8d8c6f073961cdc59963e45b0676c6b0b8e49b8cde34c36c9c98b1f25e55296f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_1 : T3 0x19e90c8b34 ∧ T3 0x3471e90c8b34 :=
  ⟨ck 19 0x470ccf322e72995654cc99d955632a74a9a2cf391c7235b1bca938e4793387c998e2c5ca672e53499789c723f236338e4b4b18f651ca6cb8cd31a9e497c969652686b4f2a9665655c8aee46c6991e3c8be548b2f18dc70ad8795945e34be4a71a5992cfc4b64738ce24ce35b2ac66e52663cb269c4d655b8749709e657325946e339e31b23ca59657c8ce5a4c6e4c972719b2a6c587529c794b8959c67e5272567298d93397952ad2a5aca5c65a59ca69ca978b1a6c6b2670d2e4e6e1d29c938d2a5dc5653c65b158d31e59f, ck 17 0x4cc364e4a74b7238cd4af199385d3c9396470f3199c8b64e55e532b26718e8b33e34c723969e271d61cac2f3165958ca78cfc62c6ce4b2e29752533a570d8e7268c95b38ee471638f294793593c2e653e3465a1d71597247623738d1b38f07e513ca5729b199c68acbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_2 : T3 0x67e471e90c8b34 ∧ T3 0x47e471e90c8b34 :=
  ⟨ck 18 0x6c5ca5c33726336337294ba8e2d38ccbc658d8b51a8de1b8e3c8cb89978ca3e4b3264677495e326b2a3638d8c7c397271a5a356859cb9949be4729655c5a71538bc66638c9c67f18e3563912f2b295a8af2aa591e46746f8cac4e7293c9962dc995396e1cca62bc58d3c8dc96964df1a4d8c78cd19ac78a62ada4dc69e33436339c96994ae4bc651f934c338de34b32718ce2e5367c61b27193e46cc558cb8b1e2b5ca4e329c7e327268b8c733e3196397294dc1e72b8c8c786b96517ca5b0d8e5f, ck 17 0x13532728dacc65a599331e470cfc9a568e1d1c65ca9ab16e34b94b2b2c6963ac96b8c6d1368d8df13935935932e34e493aae4672e43dca9519b1b19b927279532cb1a56ab0e794b0eb1c9a4f2a92be4cc72b1b952718f2593396570e59f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_3 : T3 0xd926c34 ∧ T3 0x9926c34 :=
  ⟨ck 17 0x4c8f1b28da31e52b8b65634c719ca55653f1332d19932b94f1a8de548d8f29363722ee33929a32cb29e0e3d89cf8a4bb270d99f0719ca72968d6370e8b2b29e271ace53e1d479466f06cc53e350f625c2ce8f18c73f, ck 20 0x134a8ce563723592d866c9e33c664e2a462df2991b89fc5aa36360da6e329a2ee4673247972a4c37b8b4c8ec58d959943d22df1a626d8fc58c6d86995a5715b267078e26f16993331995c56f158ae3293bc6386ccb2a5971797843e38f28c5cb89c738745c1ce4f8cd18eca51b9594f0e593e2711db1c5bc5392c59a69571e34cbe2a5639563c59387872b8b19d1649dd91c6ca64bdca36332cc2f0de53651c63c7c4d9953e28db24e31c9e5c2ce3922de3329c3d9333f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_4 : T3 0xd906c34 ∧ T3 0x341ac1906c34 :=
  ⟨ck 18 0x26ca96c338726f1324e789d2719692d61f261ce279537c5664ce31ce34cb94a958dcae43ac2e1de35329cd25ac9a4e1adc68d99e4d2ac6c47a46de2c955caa6c86d6499b94a3cc36c69bc8e43764cc6cf29659724b317a7c39363296c95a3e46c96672362f0f8d2a395c78b2c54e331ae32dca725a331f28d48f8ce56786c2f0cb8fc98c732e0e72a8bc8e5a7a31a371991dc393ca68a739c64e51e54638d7f, ck 15 0x31c720e78b2b865c9bc9660e78742caee26cca8d7278707a3cf1a5989ce456718e389af895927d8966371b18d971bc38e58d2e553235c63c933e33caa92cb951e4746e47195d199867e649f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_5 : T3 0x241ac1906c34 ∧ T3 0x12c1906c34 :=
  ⟨ck 19 0x52a8d2b3c58e3353728b27ac3330db19e4b3273932cc9964f8ca394ce9c47a4ae2c6e34f1a7c28f63079c565e465c67934a33a8e372638e6cf2994733932784f07a3e29cd0da5c998f262cab9ca98d3652ce52cf0d8e8ccb64ccb8d2cb3f0e5318da37158e3b0746cb9279c354b95c6e2b1a66653c66a99703ace0de7871c964db0e63c661b931dca1f09ee546cb18ccd5cb0d92da1cb278d457794371664e55c8d3ca93532e534f1958d645b6325b1ae55718b2d19cae54a6cbc6686ce33f, ck 15 0x1472b2a64adc9983f0ce297c358743a65934bf192aa78cc4ee1b1b872a5c9c32d2b86f22ec4e349e30dc5de3324f1728c3e2c793c663a2c70eb71a8d98cce553389c99a337f1a63265e2ce332a8b3ca68ce2cb8ccb1cf24e4aca71f86cc3658670e362fc3867932c59cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed3 : ClosedState 218 (red3, blue3) :=
(br 52 (br 69 q3_0.1 (br 67 q3_0.2 (br 61 q3_1.1 (br 71 q3_1.2 (br 63 q3_2.1 q3_2.2))))) (br 54 (br 100 q3_3.1 q3_3.2) (br 100 q3_4.1 (br 88 (br 65 q3_4.2 q3_5.1) q3_5.2))))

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

private abbrev T4 (z : Nat) := C (follow 2 (red4, blue4) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q4_0 : T4 0x364 ∧ T4 0x6b064 :=
  ⟨ck 20 0x4cc6c69643bc66633658e54ace50e7293398af6350de51c55c6637927315718d5e2d266370f278cb19718e4e3c26e63723a4d786c9d2698ac3af26267872ae724cc3d2661cf946c64f67c4595e523b9327273861e719f266664d952668f6171711d4e4cad71979532a372b18ac7e469c68f2b94d26386f269531bc4794cf19638b4a71e2d2ab94c6fc319b26b895b1b1b138d8c7e54c643d92de346c3738d32a714e319cf25661cf2325e5394b4acaf246ce34cb94d3f, ck 17 0xc73454f1659951f2532e3949e2b8d4d3ca994c6a1f8b171c98e728d672e1c58e72678c6671ae4c5b14eca73c8e0ec175e31c99b871d8d0d93e0f294f12f07a1ec938d932b78394f24738fc8752e1d8b4c9ca9e1d2d2c4e5e3550e79463c36583d631dc392b279531f9271972a56e0e4c7c8d69c5a794b2a34e3458fc633371998d915b46e4b28ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s4_2 : T4 0x4b064 :=
  ck 19 0x12cc6b2a3c6c3a8727932d9726332f15168ec9c7887d0ee553263c5b2a97caa99272c8dd12e539867e546c3634e7196a35a58c6c9e54bc658dc65931be52655d52663649ce958cf2649e1cca7bc62cb2798994d38dc4e4b633e4b28f4a4b658d26f2657931b295c3724e6331b9cb92691c7837153e4f1a92d83b34a64f0b652d71997e4566960f29c8cce34ce64caf9333233a4e64f1bc64e459cc6e3386c957f1a54b2e4632d738c2dc8d64e3c9e30e371a8e32f0db9268d61d9532b4f268da47352e46f09cb8791c3f2938d85b2e2d5c69478d29572c64af8a697e2a2e586d3ca65c392c395ca3f298e558e333297f

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed4 : ClosedState 218 (red4, blue4) :=
(br 100 q4_0.1 (br 88 q4_0.2 s4_2))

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

private abbrev T5 (z : Nat) := C (follow 6 (red5, blue5) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q5_0 : T5 0x67f47 ∧ T5 0xce47f47 :=
  ⟨ck 23 0xf2c5b259c8e52e71a38b725c61b8d29971ac8d9678d16e4af138e38d8d3196b16cae463bc631ae362b1a6633e4f1a34ac72e2b330e34aec94e789654dc6a6546f9298b71ca95349cb2a693c6cae1d8b4f8b8d45996572c3a5c8ef239938ce5962c69cc566e52b27263a3c6e4b2a7278d4a747165c4e4e5c9c679552631e32df22d8d68d1e5531c9c4acf8c3b871b8c5d194e38764d3167c58e4d92cb33271ad949ce7262da719968f92c1b39ca877c632b23c6c62cec1e791ca69b2672339c6a5e469c36649ce72bc3a16ce1ca3c6725b8b9319719478aec4f159b92cca5616ce34a78cb0df1a68b64dc998786e64dc95594e4e1df, ck 18 0x289b64e35721ab93872dca273c1d9c955837152ee34b2d1c8ce64f29bca93317930ece3ca638d2e352b865e2c59ca6e338732594e3c64df2a54b89c7286e8d64ce5785b1b1c99e15a5cca64e5e4c98cdb30eb0e370e37ca6946b1b1c678d3293b8b0e3a5c538f2a2be31ab43725a7239f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q5_1 : T5 0x8e47f47 ∧ T5 0xcf68a47 :=
  ⟨ck 19 0x1d48cf2723b299952b39c8d479653721e526f18d94e459cb1e34b64c726b26dc8ce4e4c3978cc73278b331b0b933951bc6565728791f231b2b9354e34c6bca627964ab2e6723952e4e53e51b46b1655c695997258e54e4c9b26e478cf11e564cab391cb8673c52e34e3378cab468ccf1b264f0fc35a4971cb92e33529c365c3e4b2a637198e32f298e3c999e28cb8f23593723519b632e34ad94ad71a5952ac3339e4e5e52b2398db28cbc639b2a91acb2e532e53f190e7994b1b93471994f24e62cd39e4b0d67259e23cb329c69a395c1e34c7392c9dc3986e5e4ac517c67631c478caf48e25c6b72a956598d5f, ck 14 0x1ca4bc5c696546c6f18ae4bca9a38b89f28cca8dce4ace4cf1362b8b38ab4665978c8dc9371692fc68e532c6655c7872a716e50ec72665c95963565ca9f1a4cb8ad1a376332e0e725a532f7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q5_2 : T5 0x1b28f68a47 ∧ T5 0x6775b328f68a47 :=
  ⟨ck 14 0x4975258ce725b19478ce1655c2f926d4c78ad4a4f5c60f27658c39acc7943cf25a3631cce54e5332b874a1cf1387f, ck 16 0x4cc96cc68cc6cabb2a72a562c7387272dc6666c2ca9e635591b2acb8cb23a2f951f194d951c634c63ce3c936e1ac672f0b4a78746a61de352e5278cc96ca99546f0ef197⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q5_3 : T5 0x4775b328f68a47 ∧ T5 0x25b328f68a47 :=
  ⟨ck 19 0x529cca95c664d8d713a9671965992f263ca347a1d8772474e332e2b931f24e32794d58ce1b5338d2c5ab167c66331e1d456e4764563f22ce273159972c95a79531b91c633c65f1a4d2b2653c713687ca61b378c978d1c2bb31a71e2998f2a1d92f19a372958b6658732e499cf236552e5e2cc9393c36f2a5392725a79519cc9953ca6279789d32939360d73ca68b3c659938d25b8d33c652e65378d32c6c32e3c636637c998cccb2c9b13662ec93ca594cf28b94e4cbe352b1a45cf19ce458a76c32e4cca9634b3ca78f29a87f, ck 18 0x4d079cab1b1b1389cb8739c664f2659534e471cf0d469e4c64d63e2cc7136e32c5cac98e5caf0b658e0abb19637186e7c693338d8c5c72e5459cae3327331b925c8ec58d6b2a3e1b49971a2cdc691a72798b3792ca6c8b38ae5ca0fca525d98d7c51e98d1aca64bc8cf164b39938b62d272789953b64acc6a5f265a49f8d1c732c71a93646e4f316b0d2cb91f254b933939ca394f8719748eca5936c62e1e3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q5_4 : T5 0xd248a47 ∧ T5 0x1a59248a47 :=
  ⟨ck 18 0x1c71995c62ac5e3caa730d98caf18e362d1cc7c98d961d967194e58c79461b73945ca7198cf296652f2633a8d2be33271ca58d2e55e3264f0ca787c589d95c3a1df2a65966963933338c6a572a5c6b931d2b29971aca58e3c69636329cce2d65333e498da670b8cf196392f3268f9266ca723c55b0ef25938d1c6b91c60fb14d95a61f931b29b8a2ce5c8d1ba2d6358dc19ec1cee52723c98ae19f21b8ae2f85967229d939954af1959653c5636a1acc7f, ck 17 0x47239c637158b61adc6a634bc6564c39c872e5e5513a5f2994ce36351bc68d9459e2b1cc99c67c6a35a4c6764ab263ca99e51726a3593e32b165b1a651e35e52677298ce338d2729c687719a3517c68e992de4cc63b1a9aca6b24c7e26c8e68b46e5d14cf89cc6c66c46ce46b38ccb296f21f8c572c59ca941fc8d92b9326bf19a65634e1c38f9332672723879e54a39728ce9c9359e4acc8ce78749c9672972995e4b272697263393c98e4cf83a61e4caf1a4ce70b39c1e4e6394ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s5_10 : T5 0x1259248a47 :=
  ck 17 0x1349999c65c938f0da92d2372958cf863724aecf078d38b1b12e972e51ac9b2a71a954fc98a9954bcb073979457331ae2c731a2ee5525cb2bc6961a539c5b9245e4794dca729634f949ca9c5b3296368cac8ee31cc33b1e342e8cd8719f235e49ac6b1f298b30e2bca8db164ad793462f4bc4e989cb1b28b65e51b364c33acae5325a719cb8729731c99bf

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed5 : ClosedState 218 (red5, blue5) :=
(br 71 (br 63 q5_0.1 (br 57 q5_0.2 q5_1.1)) (br 69 (br 61 q5_1.2 (br 101 q5_2.1 (br 91 (br 59 q5_2.2 q5_3.1) q5_3.2))) (br 73 q5_4.1 (br 75 q5_4.2 s5_10))))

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

private abbrev T6 (z : Nat) := C (follow 3 (red6, blue6) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q6_0 : T6 0x67b49 ∧ T6 0xcfc7b49 :=
  ⟨ck 18 0x130e64dca5397139a4cb946c5a73ca6933871a973278d36a4ca5395746cc7c392d858f879371a3926e534b19c65e52770cc672e1c4e7285f0de4371ce3466671a36f, ck 16 0x12c6c9cb2634c5e8acb649c6f1a94d9a364cc738b4d2e265c67272bc8cd99532e4ab269e33478cd28cbc9ca3cb8731f1564cb39171b6459c3b2ce4cc664ae38f1a336338b73236386c9cef24c795524e59cae8d8b31f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q6_1 : T6 0x8fc7b49 ∧ T6 0x68e49 :=
  ⟨ck 20 0x4ad19c999534e471bc71999c58e65a53471c993c6e554d431b3992b5c958cce5c35e552d469587651bca59d8d31ac4db3c8d991e4ab8d8ca6633e25c67346b49919d15b92b6531b332e31bc3a6466e875e51cb2994f2b1a55945c71e592b2e5c3991f8aca363caa3563e327263972364eb26679472962d972372f24d386c6c749479721e729a652b953e42e35a4f27194e563c51e34e1c9ce33631f1a55933361d631b2e59714e336e4c63c474ec2ec1e49d97191e4f9459b06d8dc8f932ca724e991ca7c8d2799565c8d9361c67714b8b6531b39f, ck 19 0x5326384e8dc9cf1a664b2f18e364c6714be2b0af7186d8d5499aca18d795c3694f1a19c78c7e49ca393e0db265c9362c7f183d94a687e30e65878f26937c8e395951cc938ce333e351726712ba8cd94cf127a4e358b46bc1d68fca985cc671659935e16c39665f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s6_4 : T6 0x48e49 :=
  ck 19 0x94f287931bb1ca953c714d933363179327296e163c9a7262d5b926b31b1919f13591e53c63561e2de26cac63c9792c66c6599932b70d9f2a8c971d2e1b4c658d9c66a6172ca3d3c8e64b392b30fe195cc6c8d26e1ce272e1bc58ad1c789c9a77934673233932c3b64b2ec546c35c9c9e2a5679391f0d94d9c34e62cc9e1fca4c9ce532c8d73928dcca2cb391e2c8df0e64e2958f19e31b29e1c9b1f1a9631d8671e51acac5ac5f90eb05b85c63bcc19e29b1bc30cf899c7195c54e3789cc7ca871e6499c6f8b13b296646e532b26ca78b14d3e46f1950e6d635c1df

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed6 : ClosedState 218 (red6, blue6) :=
(br 73 (br 61 q6_0.1 (br 63 q6_0.2 q6_1.1)) (br 71 q6_1.2 s6_4))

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

private abbrev T0 (z : Nat) := C (follow 16 (red0, blue0) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_0 : T0 0x6ed4e ∧ T0 0xd90ed4e :=
  ⟨ck 18 0x352719946dca6a51b8d64d8963cb64b4d0d6772463b5847cab30ea56939e1b2b48b38d34e1cf496c4e3f1658c9b8a2e74ab927299634f196546cf0ee54c9b8d319a8677c3a38b2e91c4bc359e54c7c4da25e21e64877c591b29e4d2b1ade5524e3391b18ef1631bb18d9c58ccb29f874364b87ca63394d3c6943e5f, ck 17 0x2ac39c39d11996e1cb9c698f0e958cb6362e31d4d8d1394e1cca973c92b38764773c17941e35c6949be534a5a71a995397c998d58b838f29e1a932d8e70b639c64d93638b4af91ac72391f0b5a3372a626b78b334c63635587c98f0d95e348d9ca37ca362b30bcb1e1e2b4c4a3e173b30cb16c6738f8c3879195cf0cd8b58df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_1 : T0 0x1be190ed4e ∧ T0 0x3523e190ed4e :=
  ⟨ck 14 0x528d58770d9436e34c6a3c99772329ce4e31ac792d94ac9b34a96276561b78c8d87f12cb929a61b23e798d1d1acc9964e54749f18d2b1e33179c92e5f, ck 14 0x728d8a7313bc36c645b3938c4cf86a16c6f1f18764d0f299b1a9e471b13ca8b3934965bf2a38d8c573178cac4f1ac99c4e3578ccaca5b91b219e4e71595679471f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_2 : T0 0x2523e190ed4e ∧ T0 0x1ca592a04e :=
  ⟨ck 18 0x4ccac5a65589ccb70c74b3c5a5959554b496a4d3e2ab91b1b1bca4e342f914e3732a29a5c707e50dc5a69f8b0f236558d1e4d25caf22d94b4a678e2d1f1594e38c4d971e52b617e344c951fc69391c796316fc68da3344ccbca78670cb8759c66585a51d725e52ca1da333caa332e38de319ccaca5936364d2bf91c662ae51a9731339e4ace463c36bc47991a9718e2cff25368cb396390d76549b2a4db2ac36568d58d72a53492ddc6368ac66d9e349723a55b28730e37932e5c36e0f2b25af, ck 16 0xc5878f1c651b279178d1a8f30c9e34671a77872c99cbc82367e4a73c5a25782ec596e323e55c982f14e71637a34ccf18e32b2c7932727298e5e51a671a718f949b1f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_3 : T0 0x3244a592a04e ∧ T0 0x610244a592a04e :=
  ⟨ck 21 0x474ac9ca1b98d273383c65c9c66b38c9c72998df1a6a5549638f83cb30bb8cb2388dc69f1a370b3ae529c4e3723a333ca9c68cfca5493e3273918b635c58c70d9b8c71bca33c639e4599c8d8ccee3298ec8ceb2c1ce558de3193ca4b63ca4e2b3949c7f14e9392c66e4c9ca7389cca98f1593932dc52e372f0ce1cca78731f1a3651b8d48cf931970e794ca36726b29a34dc965a5b949c99ca337839c5338dc87871e355f, ck 17 0x99c5a8b49b14f9359caa4b954ce34f1691a9c8d678b13ce2c98f1cc97314ef1a4e646b2d2cc68d98973726e2caf1a273394879c9b3951e3347813f24e3e30f0d8bb261e2be28ec4f1998d87f1938731a70e639c8e2b2f183ce4de31d0f2c539b0dc4768dc634d9e4ccd29c997191f29a327e3307b2643795ca94b93e29ca33f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_4 : T0 0x19568810244a592a04e ∧ T0 0x11568810244a592a04e :=
  ⟨ck 16 0xac69ca4f24f0e8ce654b9718e351ccbca52ce64caa3ce523e49ccd8b32671c665f0e9478e4a9e1c6c9794cacb2671566e51958f3c38c6e25b38d64c5a8aacf139f1aa658b318d94e789d30e95791b0ed26e4b1b1933f, ck 19 0x730dac9972a8b627274366e270f91f21b29b58c873b1a3d86d0f89cbc52e51a790f1671e50d58e7298b39ca362cd2ec4b98f8965c7163b951ca3592d64cf24cb4967a54dc99963364ce4a729f268d92956ce4a72b93f239591939729a78d29b2585dc4e5b95521e358cf07398b71398ab39e31b15638f196725c5a94b2b169fca359566651ac9ae531e531a1b72ac96978d32339c3ab29a9a4c6cb393b871aa329cdc993a31d8dc66678c719cb1339473b1f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_5 : T0 0x1d828810244a592a04e ∧ T0 0x3be5828810244a592a04e :=
  ⟨ck 18 0x328bb2599634c7c52e9872cb1af0ad58ca953655c72a7ca58ca78b8cb1d18c9e4e74b89b2714fc631390ecf1d24d338d4cf0da327856c6f94d2932f134b7287c6b8d0e55861fc3d162cfc68b2d095ca786de0f0ec64da783598765726b83c67318e23bc68a71dc5f, ck 19 0xa58f1873937235c659399724e4d8cb38cbc368d9898db19cb293a3c4cce367951b498f2c4d8db25938e4e533933f2625d872e332e534e3386c6971b3322ee35266d4acca98df076a5298de334ac65787513a72c6357c9a4e551b8d1b8c596471f28d8f88d8f18f8ca9c39c5a62f1f0b31b8c5c69c8cdb8b4743cb9334b18d4b95ca4e393e545ac4e6346bca9531b954f187932d91e48e5de2632bc65995e4cac3c729b29987299cb64e71996654b92b2e4c6be52699ca90dce54a9e32f146ce34b9637c8e1b84ee52b2cb8743b94d22be518d958f1b94e2c98dc59cc639723b25e41cf27298d8f29af⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_6 : T0 0x2be5828810244a592a04e ∧ T0 0x1bb192a04e :=
  ⟨ck 16 0x14ab330ae5b264798763ca999387464d9e4d16ca5595791cc6471b3b193393c878dbca658c2d59e345a3636f0ce8e4b919e145f23b25564ce52de4d307c9a729b87234e7c2e34e5595871953c3a719e54d2a9954f951b1b29a1dca4da378d43d270f0bce4b29c5c1ef, ck 18 0x2c1e38c7caca8c79552b8c6d239ca7391c9c9567268cabe4993c728e95f0c78b1b9919993949fa51b2b1936e4a4f10fb0ea1fc9a6331c1de1ad2c2f91c686af157295c9964c3bc92e958734bc9f22e9595254e4aec99338b4e1c671be4a662cf651c634ba533c9570e3e2cb32cb21b64c5597c583cad92665c71bc8d0f9c4a9ce54fc5271e4d991d332a85b9378a62f30e953e192ec72538cc7391d64cbe4d194e63c4e2eb9512f16c3b1943e1e7193c9938d94b474b2a7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_7 : T0 0x6997c3b192a04e ∧ T0 0xd48997c3b192a04e :=
  ⟨ck 17 0x1c6c995c4e398cc7c36646ae538c58f18fc5a99923790f26c6aa47b9334c5a695e29cab63472caca4759526c7ca362d61dc7c8ac7932e3199731a6563369dca4e54e271f, ck 19 0x34363c9c8da436c66e555278b64672c5e5327169f19995a4cc597268e550fc873997c649e4ac7958e587329a4f1a37934ccc9caac634e6c687959e34964cca66f2667167261b4ac78f18dc998d91b16e37c9a3959338d92726b389c65c9e51c598c5f94d266c9c5993c5a55e5306e59ca4ce5937c2d9949b2c3e524e72b298d5c1e7c63878d85d1b24e8ce51b89cd7262e2cd728d9e51ab2653c363539c638b9339319c6f258ab8b394ad1f8ccc655c9878c6770b88db3c5199ce3472399e2cc667f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_8 : T0 0x948997c3b192a04e ∧ T0 0xd6f047c3b192a04e :=
  ⟨ck 17 0x123672534a78d2b2695c9e5c92c8778bc999538d28f235e1b6572664e30e6c9994e2e7916c70e9c66716595e1c746323cec46ee55458da51bca26ce458bc363791a8f270fe196cab28d19ac68d8db8b1cccf298b2b672963947171b9537c692b267945c4f646b89c729b19872793e19d299c392f138ce1d93722d6333e19d1996c962f1637931cac99c659c95a469e259c671c336595f0c9d957c38ce0eb139b894d8e64dc99e328ab3937469e4c9ca34789cdc9e31aa34721c76f06d9c38ce93271e47c8cc992f2792a357391cbf, ck 23 0x46c1d4ab8d62f2563c538bc87cc38d94db2a4b8db16a4cf2338f21725e4e34cc31eca1e632f26e52b34c6937158dcaa7c3633998cac959cc63b92c371c63c63b26e30d5caa56957871d28bc2cbb0d8ac7e32332f1971af19968ce42e3ca36caa4a7e51c8c57b0dcc9a465de0e3cd8a8da31cf32e1d1c96639c5a8fc85e38d0c78ee47187c3e48ce72a3b2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_9 : T0 0x96f047c3b192a04e ∧ T0 0xd31047c3b192a04e :=
  ⟨ck 19 0xcab4b16d129e5c710bc594bc8e34f8c7c52e50e86cd8acbce3371a2d8a725c4eca361d8d873b8cb28f1b2726636529cb9c6978a7266e2b2c98dc998d25c4e39e4b1b71a5938b1d1b8cccb25572a65c562d65978d27ca1cf158c8f95565e1b0b4e38c6c6fc56338c6d9506f233728e32cf0c7e4a4e63c9ca58dc698f8cc23f2361e332f2f, ck 15 0x6d2a72a62d3951f29970e58e1f253638b1b1cf2a963a49c69595c99e171b1e4cb44dc65394e47c6654b3c9991e4b467e524fc39392b85e962c5c6cb87529a94f1b2e2b495ca98cf254738758fc92a53c92e78b21bcc3e5545a5ca58db299a8a7627f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_10 : T0 0x931047c3b192a04e ∧ T0 0x330a9570a04e :=
  ⟨ck 19 0x4ca6c993635d187b1a54cb987c8ce568ce4cc63653e2d1b2d19a59713a38d22f39e34d1562f19706d3f254b92b987262f29e18f16338ec65c3e3346c4d172ef1592789d943e42c6f0dc6e529970f2c963926f8c72535c51bc68ab61c2ee3f12e4c65c99c1b9e4d325c9a8e57298d78a6c936558cb58f1e2b52a8ea36c591e93c966473394adc343ec2e2a7331a3786719c6678cd1c6656f85d1b18d8d25e52e4b8d232bc8f8c4f4bc8e4967961cce552b16c9992ce57ca95990f39334778acd2b1c994671e1c9b6272cc8be4f292b15e472cb89d2e352adf, ck 17 0x3468f0b6c5d158d2f19952b8b5c8c98f9438f258e53e334c678cc5b0b398ab1f23966386d2a73f0a5d8e939394b38c8f9498f327c5992e331a785e522e2f03f8a3b30e5c1e343fc32e61a2f836d0f237186e95e16ce32f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_11 : T0 0x230a9570a04e ∧ T0 0x6615e29570a04e :=
  ⟨ck 21 0xd1ac62f292e323f1ca924de59319b88e3ce33362c9e59315c67949cc66c71ac8da67929c794c99b1b1bc4d1ab2e1d263761c9b199cb866c65c9a6968c7c46e0be718e35e46cb2a39c3a36259e478f256333329e316c8d91f1659f158d938c5a659c8e3e2743b1c3fc43791c5e554a58dc6a391e7934cc8f191e363654aacf1a3999562f19554e653c695365565e43562dc466c97c9662719e31ac5b93c3653990dd94ad16b38b17e1637261dc32e918f724d632c6cb8c562b71be5075c994d8e364b0bb2f8ca99664f1998e543a6338df28b1f1a6478e32afc5596653231ea724f18f92a5c8f2390df0ae1c9f298e4d2c59f830db272f4b294a1de4747f, ck 20 0x1c5a333c3c2e4d338b18e8dd94c6cac8ee433649fc99479278d1c668f0ee554a71b8b1a726c38f8cc36b168f31633a1af258d8797074ada1762f8b432ea54e6370d994b7139958f865ca97268b86df28cccc964f8c6c66387c877c934b18f94b29b918c6eca3c659949bc3969e1ccb299723519f29874738df0e69629e4738cc71939790ec98dc694f928dcc66e54ac635b18e1b2b63f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_12 : T0 0xda0615e29570a04e ∧ T0 0x1a41a0615e29570a04e :=
  ⟨ck 14 0x1b463b0e89c71f26594a671d963257270b7c39327959193ca8f2a5f0c792b24f91993971c35b8ca595f, ck 17 0x94e33c86d994ce386f234665ce4e31f19564731c79255c1f3c631b28f945e3172c65e54ad4695c9f265316691b2e4d3c558da38ecb872e2c36b2cc63f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_13 : T0 0x1241a0615e29570a04e ∧ T0 0x25e29570a04e :=
  ⟨ck 19 0x31c36c9c51e6558cb3c6546f29a4bc968e31c3e4e52ccac6bca8db295a3332a3c91e479333c99a4e592cc9e3372993c938762cbe4ad2acca26ce333e53298f169718e5e5134f0f231e4ee34c1d89b660e5cbc6333664c7391b0dac65e4ccc673c5a64ce54e19e51b1d90dc8d9f21c71794971b92cd31fc1b237168764b3e4d2a745c8e1e53e549a3729a1c9f23b94c71963398b86718dbc6964e4a6ca9dc4ba50eca665f92983cc8de54536793c591a3c972995e530f2a8cf19bc9958ccb92730fe4c2e94cd89677250f92b1d9318fc663a338a3739543973c69364d1636c9e46e45c56539c991e73f, ck 17 0x2b330d319e38d32e17199e1c5a571f0e3654e1b1367165731a598f18ab70e9b8d1b22b598ca5e1b0ce373c2b6f264e655946c65ce307729e3498f2c8cf26538c3f192e2cb8dc38d9463ca8db8c2e4f197c565267391b076c5e4cc6f9551526b951c5f15a32c6b874978bc930f38af29879651c958e3e4c5c794a4f8cd195725a37f0b92e2d2ab8cd21db256e565524ed4a572d1931791b23f24e50f163e2e470aec937e30e87d4938d94cc78bc5a950be31adf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_14 : T0 0x376bc170a04e ∧ T0 0x6f876bc170a04e :=
  ⟨ck 19 0x4a5399c6c666558cc964de3464ce572561732e37c3385d1a72919e3278dca3a526ce32e23c98f4bc56359378ab1c9791c958d9f20f30f443be5896570e8b1e6b139392b93293f2346cae2ca39fc8cea331b1a5638cc3f8ca63c5632b886fe24e54f19638b4f26364d383fc25b18e631f85c781f12d3b0ae3f21da4d168d31d3e54b2c2f12795e4713a58716f0e3635729951cb2569e5552bc98e332d98b5f, ck 19 0xca630db3229be54e1cc3694ce2725be3438f0d8f0df1962d8718dae2c3ca55c299f197168c6d3e4c9639598f18e33f18d91b4559ae1970eca98763ca5531e33b88e36d464d29e352d8f8d52ac98e3c38f92c970e2cf8acca16e7265992cafcaa52d2a658db8ccb166ca99e331395497967153c6a55165f84f0ec2f9469c69f21b64cd92cd9468f9259c6c71e0d9c78b187746a539726633a522d91bf1871cf93259c63ca647c6365b07932cb478f86cc59e1cb44a4ee5c94e1e5871b95933f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_15 : T0 0xd78f876bc170a04e ∧ T0 0x978f876bc170a04e :=
  ⟨ck 18 0x4c9593c995671a38c9e17c349b19792cb2f264e663163a74a5e1ad3c39a332c9b2396761cb1c9c698c3e5c64ef194e1ce4cb0e95664dc564be1963cac994e476272c7e4d4b23596ca7c36390dc6a394bca394f259299ce515b2e78d22e6349c95f81b7498d1b3c658e55469f86c69ca363c3a594ac9f28e2d1a6e1d3c4e639f0d8e64b1b898f38c1ec564ae334a7b25390ec56e5172f29362b4b3e452ec56721c71c678d3ca99529e46717c6a31c6e32c9e31c6c8e7f1932ce8cb2e2a2f8ca8d62771ac5272e4e19f8ca3cac672a728ee5256c539c9a7867232e651dc94e647ca5598ec6649b8acdf, ck 15 0x12a372916e31bc99aca43b1a3f252e18f986bb236346e497464d8cf24ae4caf83c539c85db13e18d6c691b2f252c9e4372c9bc6a3a51b87e493d1a8e15f28fc64b8b0ec9783ca4ade1b24ca4df21b589ca70dc65946c373e23b17e30f09ca4e783f187167f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_16 : T0 0x6ed7a3c170a04e ∧ T0 0xdf0ed7a3c170a04e :=
  ⟨ck 19 0x4ccc6c59ca689dc1ba6362738f192c7ca6c691e31e233b2e327872c9b872b2ce271719bc45d87872335c786c8ec916dc4e64678b0ef91b2867c5654c6e54fca594e27361cca783c3c92b9358c6c6f0ac6e392be43e0cecb468f165f0e2e332ac9c3394c9be532728d2f076e4cca7155c6398e3593c9639c3a5e51b170dc4ce4e319f835d298ce363ca98752aab2e3c661965cb8b17f186ce43b30e531b66378d2a94f463c6390f62f0d84d978bca5e2c5a5670ce964c5f0b4e78752d1b18ec4e98c8ebf, ck 17 0xaca365c996ca571664b92b1689cf8a94bd158af92b149da1bc68d37874672877247a38ccce2d2bc8d95630e77c34b8b2732c4372f8aad85f188739e8b30e53c9a8f12c96b87139b0ee4b7237c6351e4cc998e54f87533263646d934d5e1b946c6ca9aa564d4d46c78dca7c68698f19cac39e3172b8b329964c72cb8ce347c93874792bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_17 : T0 0x1b21f0ed7a3c170a04e ∧ T0 0x1321f0ed7a3c170a04e :=
  ⟨ck 19 0x51634ed298cccec391d16e2cb26b1358e33ca92d9327e26539c63cabca5350d957863b94c896f8cc678d19ac72b28e2ce45f25e534b2ac55a277c8d3631e5434e6c4b387a5c62cb8d363e548dc965992cceb0c5b93c58de1ca339c788d8c7954773199c9b929d0f0d3f158d3272b8ab6934b32ae2cb2cb1790dc3a572b2a3c9a4b90d676316cbc8c9e6570d478ca778cb259adc2b61b1d3217630ecee49c64adca790f162e77, ck 18 0x3d2a9c59c585d0f9646d8c95b4a399f186c396794acae0ec716b81b3c59657c6632738d92663717265c6664c99c6e7234798cf1a659271be5291b70c78b077e1ca8c3679ca927173c394cfc622f1c96e19d1a5593d2b85ac552e8778724761c3caf11b46d8e193c64f86c32f1783719a65f8d2399165f0a9761e4aaca9af2331d962cb2e54598f22de28f7c38e8a3e4e4ce2c6c18739d94f02dce1731cbca65594d2b92ae2c576271a9f91ca71c595c932bc39a1ca5a5ac9395f0e8e1b3470e7c69561d4a9793197266638dc9367f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_18 : T0 0xd4afc7a3c170a04e ∧ T0 0x94afc7a3c170a04e :=
  ⟨ck 19 0x54d0e38a770af26299cae4678ab1b25c56f0da8e1d871e4e519cc3c3729653c97246f8d3526ca6c7954ab2b29729e1cd0f4667268c7ca538b194f8ac729bf158c79455c9e470dc273723633f0e5932c36cab8a718de3494ba35724b8adc64f949ccb2b0e70d35ca2b39783c8cf11e3c64e1d8b8d1ca7f191cb319e52ce1b0f48cf07f, ck 19 0x372a385f14653278c7d4233e36728aa3784d94bf89c950e3c3ecbc62da3230d8f15ec917e46538e561cb2c379c65926de517263c1b91fc4d92319e1f2a8e5c97943a9caacf12e0f26793126e463cf1368c786c633b7819dca338c869f64a71c638fe468b9aca665587527648cbd0e6f838f32c592eb38a4cf2a670e660f17263ca7c8bb2991c71b18b7946ca59719719178e35a7c52e91cce53587169c68de5266df127326a4e789d294f259715e1d325b31672b87463478ae4c36caac56f14ce25a3c6c78dc38cb2e1d8a74e52e2df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_19 : T0 0x360bb520fc7a3c170a04e ∧ T0 0x260bb520fc7a3c170a04e :=
  ⟨ck 17 0x518dd18d31ec3c660775c658a731c54ce7151f8a764698f1c67c38e4b2e4a7171986f8b316cf191e547c4e5927319c9d918e5cb2e34a5718d6cf, ck 21 0x4c9ca36532b394e361b0b9b0e8b762b077238f8b1719970d8ae1f26e4d870e8f291f2879590cb8ed3e4c3cc3c6a66632c7f0d1c9c25de53516c68d8d370d8ccfca17a0f45a1f1a8dc933991e578749c598b719363f0e870f299e527271742e1b2f0e51f8d0e8ae1bc87ac3399618f3e4c74a46e5531c5b93c995a49d678c6c998d3cab2a5728b9656331e1b47ca4f164e333e34ac6ca27638d38b2ce392d3899c71a71e54caa558d727c64e5478694b2cf32653e34b273c3561cae53385738cb4a64b638f298fc4d2e3329c4d8db32e7c1e383718f15e1c99e2b15e0f2693cc696762ab91b31a392f218f873f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_20 : T0 0x3643b520fc7a3c170a04e ∧ T0 0xd66f8643b520fc7a3c170a04e :=
  ⟨ck 20 0x4ed138e4e333c358da4719e2751a49f2c562de34651f2ae453b8b33163cc6c56571bc69272e1c634f88f31ca2e533c363787272367c60f2b932b4a6a4f0e4fc5a38c37147c963c63932e2d3c5328de362de530d58bc59c58da331a9f265ac69469c8e97c6a586739279329f8cc7264b947964ce54726f1931ba61c79456f268d65793330c3b8c5bc59327b91d2b19634f26668cf236589ca71f2a4d392dc94e58d32e351fca66591b4e455ac6e3465c1f2645f8746ca32e6876552b89c71f1a34e4b1758d1f87526716527723642f9c539587934ab2e34de26a998e36387c4d93f, ck 21 0x1d321d995c1bb1c6a548dc6e594a74636378a31d1eb651f165519a7a2729d86d2ec598cd8cace4b5955c64d9a4e1b71aa8ab1cc3336b0e3365c3e3523c99b06d8f8c2da716f23658e47871938e72794c6c63718e7194f19939e2276c5b835b0e8e572e54670dcad2abc1e5c58e6549a5b24e3b19f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_21 : T0 0x966f8643b520fc7a3c170a04e ∧ T0 0xde4f8643b520fc7a3c170a04e :=
  ⟨ck 19 0xc742ea52f0ac5c78a8de2c9cc7293654f8395b29594b8cb19e3c394db2998ec3a8f233960f65383ca6c5ce4738c712f728e51791b3389d1a67c92ce2b8e2acdf0e58cb64acd1ca993599c6396c599794c8d65ca698f0e95e549a561b86ca3f1992b45d62d3c8d8b8d8b298de547338d4a9965ce34f2a634c78e307c8efc98e8da32ca6725d946cb297931c674b258b18d9ce33b295c68cd95792c9672b268a9e72a4ce39ca2e364f86636347c8e332f263871b9f, ck 18 0x4a6b2ac8b61762b371968ae1727c66728aca8f1e335c561d8cc78d49b2c38ef0ad8d9465b932a7325e1558dc5c8c71b9792cc6995938cd71a6371a54f9324674b8cf2a52e6c968b36632caf8acc7471ca619c6c78b456e87c35664e4e5c983cc9ac6e1b16f954a6629cc791f18d1e49c1e55c72f25592cd96592b25a729c8d9f232b93932786f82d633c5972a519f18b872b278cd38d4bc9983e33519c7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_22 : T0 0x388af1e4f8643b520fc7a3c170a04e ∧ T0 0x70488af1e4f8643b520fc7a3c170a04e :=
  ⟨ck 18 0x1cc93a6584f0f1a7ca662d8dc9a2b2d98cdc696638d1b1639c39e4acb2a63e1ca65c9ca686d9379499cf0d9343b326786cc569c64dc538e578c32e3d22b9378b1acc763344b325b94bc98e1b728c3e52fca66594993ce51ce2a6718dc364f1b198ba1b2e52b2c3bca5472e7194b6e3463b15c68d91d1b8dc62e53c6678d26c71969c4e39638df20f38b2c574978acc729e5471a5f, ck 18 0x469cc5339394bc651b8e34ce2c3f251e3632738b393706e53716653193cc9b946e34c6719e31ccca964a7ca33643b7239f06e54d913e5194f29e497187c6ae1a2f2cca8c66d878dd23f238d24cf91d5947178c9a5a3ca6dca5998c37236718bb92c6ca3e2c8df2a658ca7933873187ccf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_23 : T0 0xdfd0488af1e4f8643b520fc7a3c170a04e ∧ T0 0x9fd0488af1e4f8643b520fc7a3c170a04e :=
  ⟨ck 17 0x2d2ac8bc363958a74f11cb9961ccac939cb9295cc67c2b45e1cc6b27256e2d263d8d4d2563718afca9a6aa1d8746b92c995c7c992cb9478b4b162f38d439f298d2b8d954678a3ca66f, ck 19 0x1d4b32633c3691b93726631bc72958cce354a32bc9ae266e33c661c7630b7c8b27a16e350f8c6594f0dac9a5af1a34e4ae4b32761d1ce13b18de4a95c93b09df0d665631c5e519ce34e195cae0d972cb8a72b45c6a4d9c665ca998ce5558b3e3499665c587719c61ca73678cb46ca3b4a63b23c878d93e2b314b3934e35f1a539479352b312cf946b146f91c6c69978b170dc9879c199e46d2e3e24e1db0763b0e539c6b94c98f2a964f265929792b327ca662cf28da4cc9ef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_24 : T0 0x12f1e4f8643b520fc7a3c170a04e ∧ T0 0x6b552b4120fc7a3c170a04e :=
  ⟨ck 18 0x11c5547b18cd3c5c2e5c4f2a954c9c978b1731a54e6725ae4c7726564ac6e28bc3b0ab97c865b1ae2c9caa57896c62de54a71a58c6e5c998dc9958f8c645cb8fc6632d6516cd930e659559c93399b05e1e7951c3a72aac68d393178d4c5f0e46de32c57169709b271c627b2a2de523c4e37c9a2d9524e379272b8c6f8a730ed256a4b31c6f25626db0d91d61e39e4c70b398738c4ec6a4d877c6658c8ff, ck 14 0x49c38eb2a663c61d2e32c729e394f251e3c38d2d66347c4e4b1c1f1394de463c5633b8ca59f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_25 : T0 0xd64b552b4120fc7a3c170a04e ∧ T0 0x1af164b552b4120fc7a3c170a04e :=
  ⟨ck 15 0xcb3cb27238ce363652b2caaca8b653e4ac6c9b295e19ca58653f18e5f22d49cc79331b265e2a9ca565c65bca654a6c791b165c9993c9978c6c8e723acaf163a36649e472c939786763469c794ab1f, ck 12 0x1ac9b1aca635ca56643b0e95729e32c59c68ec9961e7c68d61e31b8b3889f1e4b1a95c339f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_26 : T0 0x12f164b552b4120fc7a3c170a04e ∧ T0 0x69852b4120fc7a3c170a04e :=
  ⟨ck 20 0x263c2e527b1b198cf06eca592ca3e55298de3187b1647654cf8750793c58f8c1dc57c8ce394378c6e1cb1e05c9bc63638f0d3958b34acbc25c7e2a9cc9724c786f0d8ae295b196726bc562e53259f13a4c791c78b326a7c65a32a5b9549c39b8d13934be51cc3be331cac998c71e57296958ce3c5a970ce8d6360f953ca68ce2e4e49ccf0d86b339538cca8dd38c9c36f2a4e363589ab0db158cf29b93e2cb25c5698e570ce1e3c5a4b92716ce3729e5270b570f264e3728d6278a96cb1ab8c718bc6c5af0e98d2cb30b71795723a87963e548f2b2966531b8ca5e33c98b2e394cae70cd8c6ce329ce3f, ck 17 0xca723c62d1c6f298ad06f872b70e4a7c179607caca56e528c69971365f932c591ec8d8c798c746e4c6c6f0e8653c77946b16877234b2fc364c633319f89b1b1b239e35299c6ac61dc2ccae4e34df139464ac9cbc2e570ce1b94f8d4a2e51b1f1a7125e54b585d12e6e2c2ec6bc36998cd78b294abc8d3af2894f32c661e47395c9c95f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_27 : T0 0x49852b4120fc7a3c170a04e ∧ T0 0xdfe696034120fc7a3c170a04e :=
  ⟨ck 17 0x3249dca359b158bca59714d2b89e31c663e13987e32631a64efc638c65e58c9d4791d2cacc9aa66e350cd6173c6362a35caf16a36f24d1951f169b8d394e485f15b0b576287c68b8cf25ca3a8e32c9ac6e4c74be4c561785fc6532cae16ce2c3b2e4553c2dc8ea2c55e07e347e1a93c687615771883b6cb16fc0e33e360e71b8ca87c2da2dc8d93c53398d6515ae29f14634f92ac39e270dbe433cab48e529c3e1a8b718e2c6f258f9c694c3d891dca97e164c9c967939294f19b24f1f0e5364f0e3650ecf86c4cf28e2dc691d90eace4ab4e1c731ca9f0e94cb6315ac78d15b1d8d0e392f2b0e3c64fc472c9c5e3343df, ck 19 0xc8e31f1c5387471634a739c65e34cb1b262d4e59cb946c8f0d9654f19f2528f1792e2c5a716563c993c3667c50ec5672399e3272c5f24b895b8378cb90e72aabc654ae532565c8d4f86d8ccccac7946b31f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_28 : T0 0x9fe696034120fc7a3c170a04e ∧ T0 0xd30696034120fc7a3c170a04e :=
  ⟨ck 17 0x171c9633727166338d8c6d8a6c5b8cf1a61e3468cbc971ab93279498f1a2e5c17b8d1c5b07ca631b8cd3ca94cb3a49cbc8b2da32c9f85cac63672a3ca5bc654acb1a791947e4e18f34ae4b16f192e515d94ce362c33c9e274a9c9e0f31a718e4e6871c6b72594a79728e3e3325394bca2e64bc5698f2367c6a998e4ab913cb934c93caa8b34b94b1968df8cc5c62b6371c3992d0e3c3e5361be31cb29cb13c934ae4b649567199f232e634b1e3391f2659a2d1cf933169c64b9c70e8d929dc65939933c594e5e5299c72c95392636c9e4cb178f0ce358ccbc96f, ck 20 0x967286e37076c383d931e7295a34e552b82b6c669c93e4ca99ce2ab94cc672c63961ce33327ca58e2dc990cee349f91a395c9c99c1b90f38b1fc938e3394727a25c71b874c4cc7a1cbc52b8b318cfc62b9e331992d91dc4ae5ca3ca63360f2df2559964c9533ca693e551a763325c561b63c38ccd2c6e53866dca398d18fc8789b1e2c9c36794cb7872971c2e519b7161dc98719978ac7c99392c39e52937f26963654572951f16b1b18e8f94668caec56e35329ccaa2972b95e1cd1d198dc68d3c6a19d8d1df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_29 : T0 0x194130696034120fc7a3c170a04e ∧ T0 0x114130696034120fc7a3c170a04e :=
  ⟨ck 19 0x125c9c8e5929cbc46b25f2546a4e1de2725c6932cf169f0c8d794d2e466c2e3f1a8e338d9589b28e65b8b54a3c359c66c53985b331e2b268de32c77198e538b3c5319996e632b136791b32f8cd33295c6593f2969271e64c726a72a4d3ca3a58a5cf2364e4cf8ad156338cd3633c8d646d86e4e2c7e4cc71c66718d8bca62f0e4c6dc3865765391998dc6f9468dc83e593722d94adf, ck 19 0x139b1ac6a57162d9527c9a2b45b94792cc1e5e1c8e74bca68b1e359638d3299792b654d298cb9f0e8b64b94b8cc3e1ca7078678e2d33e4ac9633719c4d81de2bc8b871fc68d38c5659c8d8ca9c64f3c8e8e679439c9949e33c92c6cb8b718363d2e37c878ce45718b1e439aca9c9ae471c6e5e5264e37156713632e33397c94b924ee2d4b878b193b1495eca660f3e34ab0ae4b1ab92af950bac36079fc91c5a68772e1aa54b745794cb0e62b2e46ce1f18c5b2cb8d2b93c399971a1e34c52e35ce4c67ca31e45d31b94c6724fc5a46cce54e2b3e3436c670d2cb8d9714c91e78b471e34a9cf0d9724e6546ce51cdf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_30 : T0 0x1a9602606034120fc7a3c170a04e ∧ T0 0x129602606034120fc7a3c170a04e :=
  ⟨ck 19 0x3247c95716532b8cb2a571ae46f258f194e1c6f11e52e1c6ce330ec7c39394b863ce16c958d35c7c27a2b2e594c1f1993718c678acd0f87c8d67299a269ce4374a53c9e34f9268ceca3954c3e3331dc638377238e31a7e324ce53c6959393c6699326e37c5990f878cc5649b3e3239e0f1d0bcb8b329a8d3c961cbc949c369b9f24b631679392ce46723939c8f8d0e591e1f19caa8c7394d8cb2cae0ba78cbc4cae77, ck 19 0xb18c729ca532f931b64651c7f28e4ace4f1a4ca95e1cc714e791d8718d38f929c1b97c6631b85e1d1a3726729789938ccbc6718ce718d91b38f134be50f2b4a931d2e7262b91572ae4c671f930d8d64a974aa7c9a8c794cb94c6a65c786d461e73c38c78751aca4f8ad38d2792a70dcaa9c6c96637caa4ccb94e391b49f29951c9cf950bb219e32b8ad3266c6ca7ca5593a1ce4cb19e4f15994a764c67394b3c51b29ac6e512fca8758a5c7f0715686e1d952bc68e3e30d94f864736c6e52c67063e2e18ff⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_31 : T0 0x352cc202606034120fc7a3c170a04e ∧ T0 0x6bc52cc202606034120fc7a3c170a04e :=
  ⟨ck 21 0xd34ab2995b316568d945dc72638cb318f8ce2e51c96cc98d67c652b9257952366c7933136e319672828ddd8dc65e4cb2e0f0ce2b2bd291e591ab9552e52cfc9a1b0da9570cc7b9436672c98d953259cbf2961cb8a7468f8c54e65c58fca523b1e4e6546733964cb919ab946730dc65c696c99ac999f, ck 18 0x528dc68d9cb24e49ae5c62e19e466d3259b8cb1cf0e6389b1593b198c7e342b70e53c34ef187a6564a56e463954dca727874e3322eca9c6c98761c96f28b94f1a2e59f2966535949d394a5e32c9a37933136cb299671a58b46f18e4cb93592b2de1b1b297265b298ad39e34cd296572ac996c6539ca86d8d65c6794a34379e5316365730a78d996f0e1739538ce1a4cf1b1e2d8c3c9b1b8726d0f652646cce551b8dc992e571934e4cf138d837468db2a7c669364f930f41e3c5a38f261a7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_32 : T0 0x4bc52cc202606034120fc7a3c170a04e ∧ T0 0x6a5884c202606034120fc7a3c170a04e :=
  ⟨ck 17 0x8ce31e4a6d871878d927c65635339333ca58e34ca3e52f0c7631b467f05e36362721d959c87e51ca9ccaa64dca994fc8e46ce46b0f8b2c6a5917792a55397c18be4696e4a372970f318c4ec5e2f871b1a1f29a5794636c706d263f0dc473199df, ck 19 0x4b348d873c98e0ee32a59f2396658d4b710dce33932c7c956599468b5e198d9a4f264bc65e0e70fca54783c738b94b46c8e7645aa654f28ce715659cab857270b3c989d2b2bb1a867f294b91b9271ce34d32c7894f60e2f0e53c3362f321e5652e2e4dcbc3632e49cae5165b19e2b1ac39b27239991e2c672e5e1b1c6719c36ca565c95664bc66e2c671595f24e4d159e259c8d8ade32666d9328f16632b9c58d8ec569f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_33 : T0 0x4a5884c202606034120fc7a3c170a04e ∧ T0 0x720884c202606034120fc7a3c170a04e :=
  ⟨ck 20 0xd42c7c4cce346f286ca33994f2e94c6c59b19b23e23d4a9655e459a1b4bc9a359c8dbc3a6952ca670ba3a5c68e36564ce578c6e49476c985a739e2b46c9c94c7c8f83ca72539634f14e5b1a9652e3c62b2e3c5946f1878c9c671fc69165c9e32e34664f58cac4d9c69b2594738bc52cb178d1cf2969323732b8cac94e38f954b38cca567e472a972c8d917e1719c637198dca3319e5f0d26e332594b70d89d9546638ec9f254e68d2ab931c39dc62c66c6b932b86b3e03ec8617d1366e362c73c6a4e78d27199c59c361e17394c77232e32e2f198d3caf1a4b66346672b846cf39130e6378caf943997258f1f, ck 20 0x34c3ca59329d26364bf462b4c5959e1b0db43953b0e52d8d89df11b1a4f89637192dc657c61e3651665cb19e5199553572655998dc99338d97931719c693aca3e1c3c58d94b9962cb1af2696171dcaa32d93364c726792cc6792c7232e2fc8ad1b2ae5363c2374a371e4b6316ca6ce55e46cc86d6c37271a932b1a9e370e58c6e31cca999e3719958aac659e1b13b1c5b8c715b0ef24cc78d473f1a687278c9e32b93271b8c723a4cf2699c5b24e1d8f8b1729670e70ad94b386dc64e3664ccf23326e3565273197199b14b3f8ccd322ba4e3496f075b0d8cab8aaf1a638cb938d26e519dc61e35b252d9c29d8d83ce3e18f158bc2e5c59868f7296a1df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_34 : T0 0x520884c202606034120fc7a3c170a04e ∧ T0 0x1c04a0606034120fc7a3c170a04e :=
  ⟨ck 21 0x370d632c9c3ae2ce594a99a54d1cf136c5b94f1969954378cc594cf92a8ce78c6399933c61d72b8d523663876496ce5297f24b354a3c478dc85dc964b631e31c67e0e53a16dc6dc83c3c8e8de332cb634e54721f2a58cf189e8cc7ca986e2e4bc65926e51cfc598792cc663e46c99392b1b39c66b2a56e459c6a8b7162c9f18763e0791f0d837c47651c7e46991c68bf1393b838cec68ba54d1e51acf264c67ca98b954e34fc61b2e46d1791b654c8f4ac1cdf1386e1e550f391b22f133e532596658c99f072cf9193c39c36722d38e52c3e54a5e4d1cf1a3631ce343f2678d2a3cb26c69ca362b2e1bb287a3e351aca3a34ac7c8d52bb1672969a582ff, ck 19 0x63c3c29bc589d838e72caa34b9f20de43f0d58c8cae68f2a362d64fc333664b2c4ed93263361f9634b46997287619cb9f0e32b2e5538b18df06d439c5a4f949a477263a39925b1bc4b8ce33c8b2bc994795718b6497170e9f948db315a4f0d6b919a3c728c6e2b26e357166c2e4cfc693329e4c353e28b6ce46ccace4c5c8e9b14dd187993952358f265f0a71f8c5955ca63729ca8d4e5361770e3962f0ef1519cca72659926b7199561dc87876936e26b28b964dc2a5e2adca54e5e0f2a5924f94cb8c3f07b94a7524bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_35 : T0 0x388404a0606034120fc7a3c170a04e ∧ T0 0xd134088404a0606034120fc7a3c170a04e :=
  ⟨ck 17 0x8db2b1a2f0b9360ed3b0b61ba538c9cdc5926c6a78b1f0ccce1b1ae534a59e29d0cf164e6332e4f8b32b29a71363c3a6727073a63331d87f098e3c64f31a36363e52671c59cc654f265964bc63690de23e4d19ca3f951a4cb96323d8cf258e9338cb39619dc9873942ee50da2dee2c7458c5ce54e7c9a1d95952e2cca9c5963716e1cae45c5c8dcc30f38f92c6634b9c1f2c38d65b18e5395783b2659d139995d839389d8d517c1b6387ca2d978c6c6c39ca9c98dca393856743f15a994cf25591cc678c8f1bf, ck 16 0xc7168cce2e0f2e1cc7299c8f8d2d13c33a33f1696959234f24e3b1594f8b4993dc61b2ba1f1a5339549e54b8c8e5e325c638770e8cfc6524de4c6a4d8d2a3f259986f25391e46fca48ce5ce29e4ab86d37⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_36 : T0 0x1a61134088404a0606034120fc7a3c170a04e ∧ T0 0x1261134088404a0606034120fc7a3c170a04e :=
  ⟨ck 16 0x2d330e4dc68d7285e27271a539c36538de31a70d949f8718df2665629ca9c8d970e78736319f24e2d86d8f0e960ecc4cf8b3c6a5878d63863c95c3c8e2b38ce55c399325b91f937, ck 19 0x3319c8c9cf1a34e1b8cb0f25e872c3e1d1a8f29c5a91bcc69c991e2fc98b949b9329790797258dc697c666653949b6531a33e2a971978c3c6cc96697c9a39365942e5ca46db2698e54f86d0f49a29bc653671a946caf95528b1cbca3c3986f91acb19c6ca7c8a761cae58d16c678d0e6c9b85638d27b2b952c6c9558dcc9bc3396532e4cc3e4395ce2b2e4b4718da47e331cca97238cc9bc63b2664678c9e33519f92c7299c98e370eb198d89f9319370d49f238b1f9198e71a744d6c931b2e351b9331cf16a1d953633c6661e1e1c67f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_37 : T0 0x1a66614088404a0606034120fc7a3c170a04e ∧ T0 0x1266614088404a0606034120fc7a3c170a04e :=
  ⟨ck 16 0x1ca94392fc346f23653164cf18e6c2e3bc8e479365361d629d28e5f10bc59a55c36a53363e321f2e654a3c9b2b19c97233994b92df19649d23e1d194e71e5326c5972389bc3e529d9446cbcaa2f0d938b279c8746794b8af132e6327f, ck 17 0xc638f32ac5a4b8bc998d651ca679499c9b71a652739635c65876463c6e531a8bc3653f2399138dc667c964e33927258bcaa64cf2b238e378d1b1c67650cd670e1d9cbc66558d1b1ce32732962f9322be463857ca8d93e4ac59a61b3631bc1b1e62e52d0df0ce51e551e34a7272f8b29957191d634b71662c3bf15a2e54c8f0f8c637136786d2c63725e46d92ca55c6367934361ec8dc96346f25ca6171b91c4f8ccf8cc59c4e343f25539986738746ca656f268c71d9467ca54ca9e271b63e346c633655c96728b659f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_38 : T0 0x1a22614088404a0606034120fc7a3c170a04e ∧ T0 0x1222614088404a0606034120fc7a3c170a04e :=
  ⟨ck 17 0xccc39631bc653957193651c8f94aec545db19651ce72659269e5338bc65650e5671367158d6e3317c865c5b52562e49f158f1999e54722d72ae52bc351eb2963167954788cca4fc6689727e32ca9cb32e52b0ef, ck 18 0x4398db18e46f0ea9b259364cc7285e5c94f94c6e15d0e1fc92ce17158f29785c9a68f15f1aa94b92971e2d3267643998d764ca1acbc39f075278cb8d4b1e198b9c995e0f29963e4c69c7c8e9934b895b19795388e531eca585de4750b478bc647d8d4c398e3c3691e2b1cbf21e6331b8d1caca6723e1e26c3c53949c778c8f18b670d9637133c998673633392b38d299cb19937e49acac6633272786f9174a3b2391ec365724da3594b4f0d68d5951bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_39 : T0 0x7114c900a0606034120fc7a3c170a04e ∧ T0 0xe01114c900a0606034120fc7a3c170a04e :=
  ⟨ck 17 0xac6b1ca38f1982f8d92b1e532f261c9e46c8f871b704ed949718cf8b2b1f12e61ad8b32ca598f31a64ce35c62790fc6633e1b1b1658dc589d628db7261b8cdc66f15a551c3e346e1aca89d8de2378ccb1b0b9f11e197159e1a35ccbca4c8f1e18f12ec9e4f, ck 15 0x8ce391ccf1651e4ae0e634f2bc635872ca6c971af07631b90e9972e31c3f269993590bc63e1595c63c91f1a3638cde551a8cbc26d8fc568cc71b8c94f64cc997918cdc991f198b1e31f8ca63c9714794e591733c0e5e172793167c694be51c3b21b25727c58e2d632786d1b2a6794cd3f294c6738b31e1ac95c55c6c5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_40 : T0 0xa01114c900a0606034120fc7a3c170a04e ∧ T0 0xe02684c900a0606034120fc7a3c170a04e :=
  ⟨ck 19 0x42dca70e5c8e672647c49d6343393c1e56565c678672c5b0fc6329a3e1c74367c6399871e8e32c33b0fc1e9438dc38b39316d1b91c56f238d938719f94672b28cc65f72a92e58b919c5c53c59e33458f32638d32e4f8b0ce5ca2ce5cb28c9b96472b3f24b9384dc78562e7271c94f153a5c585d8f18e33c3386b8b61d3e52ca64f1994d386ce1ac967f0c37992c38f160bdd8cc714f2b2393628f0e7c8d8b61c673c64b4d4ae4d3f, ck 19 0x14a8bc8d31e656268f1e466725c8d9f2a3938b5c6256e38e2ccb1b1a94de463358b3c67159b246e3479724ba49b1f8731b269479ca4e54798dc8da53e2585b0e7c6a6323c2fca3e4393770b8c738b8b5893b159764c9c3b29c959532ce64c5be4b2718e63726f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_41 : T0 0x1c4202684c900a0606034120fc7a3c170a04e ∧ T0 0x144202684c900a0606034120fc7a3c170a04e :=
  ⟨ck 18 0x297c1b38cb16c58b986d39ca351f0de0d64ef26991ca6793259562f8c9c6c659c65c995c9bc661ce50d9b32e263cc99393b291e54f24b9bc31e0f8e55943b951b318b9c3f, ck 19 0x4e9619c78cdc49d232cab0fd95532abc5a4752e4b31b13f2a61c9e4594f873270f1e494e5e4732996994cc99d1f1665991b2ce7164b8ca71e7146d8c6d8b4dbca398cc712e8f946c64bcb391c4adb2b264cf172a937259bca4b8b64ce51ace1d631b25b1a25cbc4e991b61e53c96347e46ca8cf94716726c938dc32e1cac7c9588d78cdc6358b53629e2c64f2e4cb17492b39b8c5cb2e2b2dc1b99898f2c363e2971c63ce30f782ec338b95c3992b8d8d47ca99327994cc8fc8c36c6e4ce533f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_42 : T0 0xd10684c900a0606034120fc7a3c170a04e ∧ T0 0x910684c900a0606034120fc7a3c170a04e :=
  ⟨ck 15 0x2d44cb19b62d33c568cb86b1b8b0d3b8992b7c9198f1e4b30db164f39330ad86dc87c8793bc998d8ca61f2a58e4cbc9e354338bc5b1a5479543e4cb467237c93874bf15938723c6b8c8be2cb2c39e314de2ca4ade518ec633ca65178ca91f8d468f2f1631a378c63cca7f, ck 17 0x71b4a8ae3637161e538bc6583b2cb16e31c68e4bc659aca3e53319a4cdc5a32cb8e570ce339718d61fc9959939345571d2b386718fc613b294dc791cca58ae92dc5792ca978cc1e9716391f291b2e471f118f91d9548f791aca633ca68ccce51a633c2c6f8b1a9716fc9259ca8f8787199c6349cb93c993954e96555e29c598bc874e31c37c91a6787e30ed1a1b7198dc332d8c3933b8c99df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_43 : T0 0xd321180100a0606034120fc7a3c170a04e ∧ T0 0x9321180100a0606034120fc7a3c170a04e :=
  ⟨ck 16 0x9cc54e72633985d89c37266c64e3e31c9a73272a3b8d2cc68d6571a64d597ca3389738b3263392f18e546c78f8d2b932ac9395ca64e33467895c63719f22ba46b7c99538d2c57950d3963718de495c99f192b998c95ca39c73265b158f9293389d9c6a47631bca53bc34c6e316479f, ck 19 0x150e61f18d962dd256364e1cf192b89ccaae51a952de06cf0e531be4cc71a92be349c9c6459e365719992cb33958d1c6f258cb253e2ccb3295fc959989b494d32e34573e34c9c361ce6c664b8d38dc38e17a51f8668e54a9e3925c98e5f25b185e1d51e18f8c7e51b237238f1a393952e354ca729b8cc673c946e933961b3651e352dc8d8e54a678cb2729a78c99c99c965c6938fc1e634d91c63e499d15f1662c66732e43b365643ca58f198bbe32c670f19c99a3c4ae95933951b7268e4749e362c8e71a6f2664d917952563c7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q0_44 : T0 0x41180100a0606034120fc7a3c170a04e ∧ T0 0x280100a0606034120fc7a3c170a04e :=
  ⟨ck 21 0x36c65d09ce718f0791d3296e54ca714f3253c52a78c6e4f8a5a478b2dc5a2f0cb8b39724b958f2565295c66b877239e471ab24ce51b18ff22719643ca7e2c8e33ca58673e0e8f178b1c9b311f8c68d26b29723798d2f28d5331b2e1a713b91cf917238b195c1b9b265f2a4a37e44ce395c19ca69e34cb917ca6968af2a8c9e2d58cf930bac68b1df23691cb23398d60e7267c8e35e1ca6e323a4c790d7ca638e72958e50d5cce272ac6fca694b949652cf0f85e32c3b29872798ce548fe0f1ad8985f292cea6326cc71a4f94cadc23978dc627471f8b2663a652dca60e5c6f28d2e3c39391bf, ck 19 0x4cca717196ca6633a654b4f249e49e1cc7b1592b1732a787630e3f239593983f24c672b30f856358795338a6ccbca65c62c78e49f2a583b328fe4ccc3b264dc394c962ed871d9c396ca3e32c646cae34e47c4cf298f932ca9d1a3167326b872fc2d86758d39952728e1e551be50b2796323cbc3663e2c871f0732c8ecb91b22df264cb9583d86c9a37f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed0 : ClosedState 218 (red0, blue0) :=
(br 78 (br 118 q0_0.1 (br 100 q0_0.2 (br 124 q0_1.1 (br 82 q0_1.2 q0_2.1)))) (br 80 (br 100 (br 148 q0_2.2 (br 36 q0_3.1 (br 8 q0_3.2 (br 162 (br 42 q0_4.1 q0_4.2) (br 176 q0_5.1 (br 190 q0_5.2 q0_6.1)))))) (br 118 q0_6.2 (br 124 (br 76 q0_7.1 (br 82 q0_7.2 q0_8.1)) (br 130 (br 91 q0_8.2 q0_9.1) (br 76 q0_9.2 q0_10.1))))) (br 92 (br 82 (br 48 q0_10.2 q0_11.1) (br 94 (br 48 q0_11.2 (br 104 q0_12.1 (br 72 q0_12.2 q0_13.1))) q0_13.2)) (br 120 (br 118 q0_14.1 (br 124 q0_14.2 (br 94 q0_15.1 q0_15.2))) (br 122 (br 118 q0_16.1 (br 124 q0_16.2 (br 100 q0_17.1 q0_17.2))) (br 126 (br 82 q0_18.1 q0_18.2) (br 72 (br 118 (br 96 q0_19.1 q0_19.2) (br 100 q0_20.1 (br 124 (br 89 q0_20.2 q0_21.1) (br 121 q0_21.2 (br 94 (br 136 q0_22.1 (br 130 q0_22.2 (br 127 q0_23.1 q0_23.2))) q0_24.1))))) (br 104 (br 82 (br 90 q0_24.2 (br 89 q0_25.1 (br 94 q0_25.2 q0_26.1))) (br 76 q0_26.2 q0_27.1)) (br 96 (br 52 (br 127 q0_27.2 q0_28.1) (br 76 q0_28.2 (br 40 q0_29.1 q0_29.2))) (br 48 (br 128 (br 82 q0_30.1 q0_30.2) (br 152 (br 82 q0_31.1 (br 94 q0_31.2 q0_32.1)) (br 136 (br 82 q0_32.2 q0_33.1) (br 144 q0_33.2 q0_34.1)))) (br 40 (br 128 q0_34.2 (br 136 q0_35.1 (br 160 (br 68 q0_35.2 (br 76 q0_36.1 q0_36.2)) (br 152 (br 76 q0_37.1 q0_37.2) (br 68 q0_38.1 q0_38.2))))) (br 32 (br 76 (br 136 q0_39.1 (br 128 q0_39.2 q0_40.1)) (br 52 (br 128 q0_40.2 (br 136 q0_41.1 q0_41.2)) (br 68 q0_42.1 q0_42.2))) (br 128 (br 8 (br 76 q0_43.1 q0_43.2) q0_44.1) q0_44.2)))))))))))))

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

private abbrev T1 (z : Nat) := C (follow 17 (red1, blue1) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_0 : T1 0x6bd5c ∧ T1 0xdd8bd5c :=
  ⟨ck 18 0x1552b1b32633b1ac2cce35952cb2c8dc19e46f0e6687946f2e4c712bb2c67c19e5136651ae5c994e4cf2a51b958d4f8d2c387e50e65d25c699bc2594f9391c9c87e5c8b393870f30f385a69c38f23a72a93378b269529dc9338e16dc3a3c97c99665328e749a529c6e46ec58e8c9c9333f834f2633a4cf0e3c61f8c539ca662be51387c695386cf0db1273918ed928f62746f11e94e1b27949b2cbf, ck 19 0x346a5cc38e4dca98d3564b86d92c5c6c5b9546caa8dc570787f09cccb938caad235c8e4f17ca3954e32b908ede31a2eb1c56e4a6c3f198d2c47b86d516b8c9b0e571e4d8ab44eb257265e1a2f01dd95c68fca8ccac65e394b930f3c4ce4d8732b239e3934e330f8c85f2a8b1f23370e3794678d1b21b3934a4dcaf1e52c2f0b65487cf22b95b19959f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_1 : T1 0x1b99d8bd5c ∧ T1 0x379399d8bd5c :=
  ⟨ck 20 0x2963c658e5a5387316a785cb259992f21f18c799c564ee5299c38d83dcb89d2ac4e4d2574ab19e49cacaa672acbc598d33b0e347299cfca616acb6336358ccacae471c9939e471b46b1f128f617963531e4b49967c59664b919b311e3ca319cc7c9985b2d8ccc9ce372563e343c1e5738cca53c9b1698d79295c959972661b7292bf129c9a378c8b9ca9a31a9c6e4a7c663722e64b2e4ac6c3c79327e323c39ca91d978cd3499565f, ck 19 0x134a3c91a63371e4caac63e262e5f059e2f2398f02bcae1ca366c662e34ce6333e532cc63ae1b1671ca6372964b2f270d2c6993b391b0e3cf2586ce78ac5aa62d8c6f2a3953c5f294e51b1e32cd4359532b8dc52b9636ca66a5638bb866c6724798d592d0e5cf8c3a33721e38f8b0e14e73947c9a4e3478cf23683c697f253663338c3e4729e46967872c6c39929caf8d4aca19e571c6b0f8a9729ca61f725a58d391a5792d11f246e438f1ec2f2686d87e4c3ca5ca65e515c8ad952f158e369723538e1f899565271c727c6598e436c7c658d278d8bc69949e49cb39f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_2 : T1 0x70479399d8bd5c ∧ T1 0x50479399d8bd5c :=
  ⟨ck 14 0x58c7d2c91c763591b474e522fc338c6e1c793272e0f19d89ac8d7932362d1b3c378c69c6664adf299830f38bc7256a8d5e316f, ck 20 0x545687c387c66b1a473c93992e32d8c55e4c99718e5cb9274a72cb268d631bc64e714e33792aca365e53306e59329b3ca358a747c63719398d4c9e5658d1de18d8bc9b2a78cc9c69c997073933d2349f28d31b878742d9e0dc79528df19f07a52c34db951e1c6c8f1b0ee52c3784e3968d88e5c6647871af2969c597926363714e9c9bca532d2c93b9591b325b8743b26bc3629e593c9b8a998ac5ae6199ca394b1f0ee4d31af190f9c62ce4ca78cc79e5238f245ce270b9f24e951b26b94ac9e32c936c395f24b3a4f1392bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_3 : T1 0x1a54d2bc5c ∧ T1 0x1254d2bc5c :=
  ⟨ck 15 0xca7271c94ce3619c71ae32bca98636cc791e2b254fc653b2334e39332b83c62f1a3f, ck 21 0x155234798c9a3b1b91abc396c69591d8d7145cb8cb1a65e5471f07a3a4e364d942ba59d1a78cacb97266319e350e2f1a78b319c67233c4e722e94cee32637264f298d4e794ccccc6965394f1a1b646c53d8d95c9f29a329ce61a3931b4ad8b4e4d2f2172b94d8f85c746948dc9e63719964f28b3934b9572998df18e51b9265c71e5391b182bc5e327c670e64f95326b29c65a5e2962e3ca8661de4b70eb15a2778b1a68d670cd33956579333c8b4e1c9b2e16cb389b4ac4e5d8cca56c9c38e37c596344bc6c4dd161f89a363992d391f29937159b92378744ae3a516f133a33e5166672b079c6656593979169970b65668cb2f28e62bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_4 : T1 0x1a40d2bc5c ∧ T1 0x384240d2bc5c :=
  ⟨ck 19 0x3ca93b21cf2c87161f1b9718e4b6ca594dc54939ce473199c999e4caa931e472f84b2f06f905f1964cc9e1d91b7c5a6364ccb8cab2c8d8c78b2d97294f0b91b92b61c9ce532ac7e4719633a3627e46c8f2364ab3f10eb593313cc6678b34671919e68d1bf154b2e16b4363e0d9c369345b1af951ac638ca7c6ca54b8d49a8f9518af4bc8a5b3e47272ac2c9ee349c68ecc652b2c62e739456732f1365278f236638d633267270e6c9a1f945a72cb1b299c95638ce3c695e51ca78cbf, ck 17 0xd24d933ca98e391e49c73c633c361cd43369f17198d9568770c6c98e72653ca5f139899c66c5c5bca2d1963e4c71ae1572791c863c6e655794371a374587665533264cf95e1c8da3c0b3cf0ee44a5bb2530e764f23371a4d958b91ccae477915965c1c7951b97294ab9393632f2a36e1a8e389733ca5386cf0b663658c6f1aa4e62b167f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_5 : T1 0xcb33084240d2bc5c ∧ T1 0x8b33084240d2bc5c :=
  ⟨ck 14 0x10f0d39c2e4e5865d1b86cccf296469c79529cc8b9f239272b8c5b619d23ca72a37296c61e8d7c58d46d9471c8ae4f23b8750dd2f, ck 19 0x54a68e51d955cc968d9951a5f15381be64e6272af186719d961cc9e594c686e29cf8d30c7ca39643f95163b0da558dc78ac6cac69c63658cf09e58a53ca9e2b5258fc5a8e1b2e18f86d0f91c4fc563632f0e6e3463719c659969966c4d8ce51d468b3e19dc4e1b6a4e54b497158f4666bc1ea4b19e2ad27872cb8ccb0ec6f8a5932d8cd2b4bc5952e467c3a83724bc791b89a5cb4a5647f0762cd3f0b263c7268cb62f8c56c8f8a371b9469ca63a4cd65723382f43ae330f1f150d786d91f8ca96725372e1a66364cf1aa728e31ace549b173f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_6 : T1 0xe393084240d2bc5c ∧ T1 0x1d12393084240d2bc5c :=
  ⟨ck 20 0xd1a72671aa4ce51e33364b0dc9cbc9a9362373c661651e3c6599565933e332ca94b89b970d53f290e5e2a71e33236327e316dc8c72ada356319c978671b199ca63633c6e5171ac179278cec1b2e531ba1cbe2b3138f265ac8e85ce3c1b937c9a332b138e5719a1a6ce1de0dd1c5b866ca3399ca955a5e28e565632743a5c97caa9960af62ce2a533c3cabe2c71b48e58b8bc8d68d9538cf07b1616e661d95319f9541e1f1961f63132d9c4d86d8d8538dc370dbf1a360dd8cc96678c670ec70e1e33e28ec39b2698de2d3249c6e1b382f3c638738cb392f8c87a91f1a26e3332e52dc64673956c8e396f, ck 19 0x4a358e4cb26566731b8c94d746e4d4c67937161cb646c55c3b393456b8b83c59bca263b1e1a6c6f18d8b17931cd09ec5a4dca4b956794c6e23c3178cb8b1f91b1a7155923ca362f19b8dc2c6c6e654be5268f13664d1a7c638e2cd9439c3b94be232cac71aa79319d871ca7ca71998bc6582bc9e4d91b31c7f1998e3474ca1e3652de2cb27271cca932c9e1dca658cb97949cc3c93c871f2781dc3a3c364abf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_7 : T1 0x1512393084240d2bc5c ∧ T1 0x1bb5e0bc5c :=
  ⟨ck 20 0x1ad25655c1e9a49b8d587935172c727c4a719725b82ee2cc36e3316386968f2be4c5346b48e73c4a72a3e18f62ca571e1b71343e4d6634cb92f2966593278d15ad8cc72b7857164c72bc8acb15e31879f03c7a6650fe13c35b058bcb954c656c671f2698d3a4b931f1a51c3e65327e4c667289c57c174eca96313c5c2d4f21d9562b4ccf0b9593e470e716326e5c372367c6654e518f3951b1b8c9ca678acc3c5c9a59333c8d66272e1af8995c70da3c6569c1e362d38f86c729719995b18d9362b4e4cc64d97e46caa65962dc8cf12cf0b94e4cbf1651e4791e3446d8d78cc9c6c59e475194f1af86ccab19c307d0d47b86b2563c38f25a58df2a995339f, ck 17 0x2971c98f126ec638e723a3a962cc6795361b3931e438ec0de8737caa453cacb8b075b8b0b85b2dd1a1c7e4b269c9c5c6c4ba7c06771ae5465e14d952b6255b16e571caf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_8 : T1 0x37c3b5e0bc5c ∧ T1 0x27c3b5e0bc5c :=
  ⟨ck 16 0xcc671c938f0e37291e728a4e7873238bc6782f30ec7273ca651968be52728e5657163b9349991c5f2c5389c9fc631e64d8d530e36827c7c978b18df2318dc6a1e2cf158cbe530738caf1a5f, ck 20 0x196386c794673c6630e8bc9e62c9959f262761ab31a7ca23e2732adc96529e53c951cd8b24b4b8e725631ee4f06cd8b3193c53c6f2664d364c9d21ec39b1658599c671794dca4d8f927216f864f16a2c71c370f94d39625b5e4b1b1599c9a31b3ca34bc3ae3195c6c632e34f294b1abc56351a7ca8ec9a2e9633c4d1787919c65e5523971e35272fca1d986c38f8c58adcca6347c3ae18b31cbe351b2725c8739463e526cb72a5a47c98e6439d650b93c53997147a7e528cf14e2dca61c6cce684df06370f94a378cc98be3714e4c93b951e2f8a732a5b1a33963c64a7ca598b33871738c3597192cf196378d165c9cce3951ca8f2af0ccb9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_9 : T1 0x358c31e0bc5c ∧ T1 0x6c858c31e0bc5c :=
  ⟨ck 17 0x1d0bcb2347c698e7245b292e571ce54998f9498ec8abb2e51969caca9a52ae4e2d2bc8b15c79167c6654ab8c5bf23239cc59e1935c794c9c9586dc792d0c5dc1c7946e4b3c64d9390df946b266ca638d38d0e5c67199378dc647398d1a4bf19a362ca9e33657c664749e1cae307c3e4d529e32599c6b1c8793cae4a4e3c98b4e7c99a1b523e46cc4bb26e162cbb19ca331f86d2c3c6562dca9a2e58bca8e4b4abf, ck 19 0x2965a1c5c959c3a8789ce79258be30e7c38e1cb3254f932c39971953f18cae0ec6e4c9d342e5794696c8dd91c3c8ae771a93658d19c999965e2cb1c6c671956972331e1d794d323791cb0db2479b2b06e15be2c56c5bc8b1c9e564ce30ec732338dca4a6ce267e30c5f4c8a7e3272a633bc6659329c65e2ce64b496ca2b1bb22e4d3c53a549de4c6ca6ca6c66b186b7269c9c8ad8d8a71b952e48f7872a671933ae23879b09795c68e4ec8cbe2c6c1f2933f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_10 : T1 0xdd8c858c31e0bc5c ∧ T1 0x1ad9d8c858c31e0bc5c :=
  ⟨ck 15 0x54b06e8ec58c6f127a372563349f136319721e662f28e999478e1397792aca3b18e8b2671e554abe4acb1b18ce4d6c9729f, ck 15 0x1467939262bd2566337c6394ce31d8cc9381fd934a972b198672e4cf2a39568d7c661e4ca9b2795496b07bca396532934de46c96c56ce54d613b1ac7c99539947198b25f29a70c65e4cee0f30eca9ca9564cf83332e5cb944f28acb7199594ab9872b6c499758726df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_11 : T1 0x12d9d8c858c31e0bc5c ∧ T1 0x6ed8a431e0bc5c :=
  ⟨ck 19 0x1a59b2343e972662e32e58f2a592c3dc994ca656c68d716e331e1d18f8c97725a5278a99d86566d38a58f30e7ca649b92c5a5e1b1e50678f2f0ca5716478b7137913c938d1772a5795353199b2994be1c34ae5cd24ce649cac5e4b327954b8cf859cc18dd65273c6958d5a51bc67c49b2c2f28e1f94e31acae3539531c678570ccf30de0f24a4ee34cdc6a45b634a9f252e31cf8628d9578a7c9a56394e70e2d78c6c8e4c78cb23f136338d7c388dc3e170f986ca7943c6939ca474ce18f4e34b3c6e31c64bc3b2a9c3f, ck 18 0x343734a2738e36455c78b1a54bd19651c7f1a295dc968d4e48f38b8caa598f2c9a4d922fe4ccc67264ba34a9c3b942ef2693957c2d65516e523cb32671ae4d29c6e52b33c654628fe4ac3a9c9ae3ca2d1b38c9caa4b71a8e57871673c392cb89c732578cc35c3672698e71a387e4c59c62b91bc693c6967913c5993c0ecb8df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_12 : T1 0x1a5560ed8a431e0bc5c ∧ T1 0x125560ed8a431e0bc5c :=
  ⟨ck 17 0xf1ab0e9c965c3c68ce4d93296f1a561b63594d1bc2b392cb8ac993e4ca96f0e8ce31dc8d393884f719c69e1d1b9468e72599c55391b8f8d4a5c99c64d9c8e4d3c878fc5596138dc98b278cc71a665f88e3ce4c659c83fc568e58d1b9438f94ac96790f4f, ck 18 0x14a3b2567268d992cb386c7299a5e4acc9662cf273c8cb947193785bc93946c6e533c364b87949657267329556549e64cde2cb5264e36c3a4cd9b18d339f219e64c99b0785e3e1cac55d86973879331c98cd8cf24d95c2b591731c35e54731672f92cc695d19339951f26271e2cce532f227a0f0fe493c665728b71a49e89f27238b7c6aa351e4678d2ce4a731972a653e4a636722729e8cb47c1e64f16332cce8be1d1740fb1398737927295c5a3c64ce62df193629991eca6ca39b8c36570d8b398cf8d2b1a99665c64ce3ca87e346572947c38f7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_13 : T1 0x1b2160ed8a431e0bc5c ∧ T1 0x35b32160ed8a431e0bc5c :=
  ⟨ck 19 0x719cc63ca8cb64e2732b19e58d1c3c563c71ac98d9333f0b598b651996c6e23876521af8b16f19934a7e4d4f168e3247790ea762a72a364b78d32e2d2a6c9978b25c9c62f19a598725e4af870f1c1e387f0e8d383e2319ec2f32e328f931d26538b38ae33253e1b47e4a9cc6634959e1b4ac6795370ce4d33952b874bc391d91f943c69c3b25672938735f2564d30f83c65e4713d3296ca9e52b932ace4671967c952c8e7866ccb925c3e3455c9c62f86ac5b298c787c62df, ck 17 0xc2dc478e7265564c971f18d338c722f1f26638b628d5c663654c7c9f14e1b6564cc687b932c8dd87c5954e4ca6597872c3598dc633e32730e3ccac61e5533e4a672c9a1ce7931a5c662d638e5c5af2909e5cc9e2cb23b8cc971866b8e4c7e1c65a1f2c876f261e4b25ce12e4bb1c3961c6764b5c662e3361b718d99549f8c65c371656391ccac99e46f138cb7079339593792a35b391d23c32f1a3a5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_14 : T1 0x6e65b32160ed8a431e0bc5c ∧ T1 0x4e65b32160ed8a431e0bc5c :=
  ⟨ck 19 0x534546d9c4ba94cce358cdc668786a57139c64e9e26a598771b298d31c4ef0dc6f2a652b871d931b1a791aca4cb63e4d32b1654bc1d9934be331b0b5cb24e57c65195e346793546c68f3931cc7946c98e2a723719e1667b1a990be459cb3c8c73a8fc1d617933319ae51b1a333b931a36715a94ac5b92d3c665c3619e2dbc4e2ccba4d85ca34f319ca5ac99478d8d718e38f14b378ad192c6e378cca72664cb8e527916c9dc63a4e24f29f25b9470b59563c8d2b8e2f261cf1995f, ck 20 0x31a4f2aa8d9932637391c6e586ce4a6c6cb326572c6f0e2cc593c6e3871c9cacbc38e2cb8d1a373c3a331d873932ac3f12b539346962b79471a762cc722e2764cf271978c9c1ef2353934978ca7139738d4659b8a49f0f13995931f2b89c93e52729ca91a6573c853c6e956c51d3a3952b2c8aec4e63c553965f2563a1672c39395e1d1b1c7932cf925c3cd16c99a38d391c7173c16e95caa1cdf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_15 : T1 0xddb188a431e0bc5c ∧ T1 0x1ac1db188a431e0bc5c :=
  ⟨ck 17 0x4a6ca654d2e7262acb8a55cf29a585c78dca68d26c665ce1d3c58e98e1c9b7287651d2c9932e2ccb1f8c17c9e529c7ca9963338734b0ee4ccc6ce278d1b29956635723591f26971b932b92a878f2e1977, ck 19 0xc671ca936717263590f1e31a5f2a91b0e34fc87931e291dc7ca6a365651c4b3ca6655951e7874a9932e657292e9785d0c798e3c4e54a7c932b8dc8e865f1aa1b4c69e474e532d919c9fc2e564a67394873652f12f18d0df931a5694e2770e654e49ce7299394e2f1a1ee46a7320fca6370c79516d1a3bc4e272fc4d959390ecce4cc62b25b94e7195c4794d978ca594af1998d9ca6a55b29a13d2d8cbe52ca2a9c97c8e7c95a6271a7327269e4539266f0ae78ca75249d8dc5878f27c31b3918cb971aca8d791732963a2762b3325c67c54e3364cf0d9ca6664f8c69ca73261d3c6671a54e9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_16 : T1 0x3642c1db188a431e0bc5c ∧ T1 0x6b6642c1db188a431e0bc5c :=
  ⟨ck 19 0x2ad298c791ec66594b87383c96c965e2b4a8d87f1a366532956e1c6b2ab18cf94cc38ec5a86e7954b2a70765953c60f895e7c62d6554ae53c28bd1e4d96319c34db8732ab1b21b4ae4e3e458e71689d3c94f90f0db07a3cb2693e1a8ec63c3c69396e1c969f2583e2d3860f39714793c6b865c97394639c3e32ac77, ck 18 0xc3596538c9b3919a2f2a6c6e1cc5b216ce30f721b67189d91c7ca58e172a78cfc9a34ac6e58d1652b946770dc66e2c62f1a5ca6786ccaa65c8e9f20f9398d328e724f91ad46c68e2f2591bc59e53264dc8d7265ca9c65e323c26cb8dc55a26e472e523735dc9261cf8c3e4656c5716a388f49f85c68f198ce4dc333f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_17 : T1 0x4b6642c1db188a431e0bc5c ∧ T1 0x1b14d9188a431e0bc5c :=
  ⟨ck 19 0x1a98f22d631dc398e87192de37198e52f266592cb2e595c4b8d4ce529668dc8bc95c98d2f93342e19e45a97c33a2d4f8d24c9b86d7196792729e2c319d166f254b38e61b32b95c3a38fc38e1c717933271794acb91c6b23a1e0be34f28b8f26633962b1a4e749de499c669362b2c9ec8b2791f28738e59f18ae494e7126f163633950e6d92f2938adc360f45b2a7e301f986e1bc1ea95c3365618f3c8ce619c8e6cf93238f1a47c63c58b6661b31b89cf136e31c638e7296b0e1e9343f11b92e3c9478d1f95293ca9359338bc98f0b2e3327263716e25cbca2a5ce354c699633e264f1722e6c78a9f19958e2d932634f863c64cff, ck 17 0x1a31e2a71c6e4bc36a26dc4e39951cec4d6352e27387838f3158f0e6f298d2790e70e38c99f28ee4d47153b19b2593ca61e55bc4e1b94a78c7134e533c638b8c7e49670e9b0dc46e5f18cce4b5859f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_18 : T1 0x37a314d9188a431e0bc5c ∧ T1 0x6e47a314d9188a431e0bc5c :=
  ⟨ck 19 0xdc59958d856d269c665c698ba4de545c8b3874de488fc61cc6fc1e8cce4ab0bc5e32cc4a5ef06ce33836c346b8b7c52d2473b1547b91ad24e4c6e56378c9b259479658572bc968b3c0d739331e2ac7f16518dc6b95330f870f56193c2e3932bca9e546b299f, ck 18 0x34ac9729534eca5ca8e694b39479cc6572592ca79471e48f1638b1e5e3546f0c678c63b068de46f9522f8d387c2e3594ce41e4dd9543b0be334c94e0d6d929cbc9673c38b4c325876e4b3e3286dc7839c3e318f07719c9a394738c6ccabca62b836e46ec6632ab92cb90fc56f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_19 : T1 0xe08e47a314d9188a431e0bc5c ∧ T1 0xa08e47a314d9188a431e0bc5c :=
  ⟨ck 19 0x1458c99e2cb91c670d9e1a371631e54765f0b4e62f250b725ab8ca78b38c694e6c33bc354cb8cc96678ab31c5a99533e15b1729c56e0e3670cae4b86cbe318e5565c54e3652cf0d29cd8b2e534e728d7c5173613cab1a394e86714e6c5b652b0fe2731b834e70cbc3c99664c6a7593325f935432b97c387190f8d4cdc68e63c9e4d946cb0ba378879729c3393c664de4d2d34575254c7396c64de3073879c8ce5d07f, ck 20 0x691a786b18de323b2c9e26364e4dcb2b2a5e4c9c68dc599cb23b167278a6c963c91e4c7ce447d268e71a1cdc4ce364e344fca560f6466f21d90de52ce4e1cbe49636672706e2d64cbc98ae951f1629e4ace52fc178d2e25c68dc64b15b873872f2637135898f9719439b2e346957e544ce5715a38b570acbce328dc72c65339371661e1b0e7392d861f932a96f1a15e323f906d59cab1caa38cf262d467c6e2c35b26364bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_20 : T1 0x3379a0d9188a431e0bc5c ∧ T1 0xda272379a0d9188a431e0bc5c :=
  ⟨ck 19 0x53639c663471b27c8bb1aa31e47712c6742b678d498f287b94acca8f8ac9c3b11f0b29ce4b331f157ca386c8de4e29c70f8d351636570cee32ccb2b29595cb2564e272d871b3e325c39729a3c38da728d593472794ad8cb1fc94e4b9516cb9171a59b89cb3079f233a178ab64c36633e4cc3d1c51fc69931e4b9650ce333c6c39653a7c39a8e2cca3b83b2595c87c867f, ck 14 0x34952729792cc6ac994ef038bc721df20f21e4cfc558b98a9e4738cf18e8a95e8cc749a78c6971b634ad1b362b4a5e53453a39c686e71633c4b65f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_21 : T1 0x9a272379a0d9188a431e0bc5c ∧ T1 0xcfc72379a0d9188a431e0bc5c :=
  ⟨ck 21 0xb3499358dc0dd5278b2e3651994f459bc6561c7639a54c6f0e1d8b586d834e5659c5b0d394cae4b64765c934c6e4d9e32378699d1987d723591e30ee1e3162e27c8e458f0ef29636333629c643f2be499d32c3a239e94b153f0e4c5e578cc994f61c553971a4d8cfc664c7a329c5a78ccb2a71b1b1a957138d3929cf92c996e1734691b2f06d8745f26871e391f8b2c72393c68b394cec559c32e23f8c3a5c66949cf2a8b4ef1636465964756e46939952adca66c998d9e54a4b1e91cbc993633c8e34b8d8b45cf926374958f2a35278ace19acf83ca6cc99393497b198ec6a1f911cbd30d4f19c664e1df258e863ce0ce31d92f0af19a31ce558f94d0ef, ck 21 0xb3462d3a4b8363d8cdca4b1e39c60ee6ca698d33661cb538cc6ce53862ed3c1c7348d98f462e726c596794ca55c8e71b136bc8d265859f9263a333c78c9e1d28dcbc0ee1b8c4ece2ce19c5a53e4c6bc9a696531c3578d15cd2366994f0f946672ab13b872b8cacb528df296586d0eca594be23cca5479c58f0c9f8b26792e4935c8db256c68e96bc9a594b8cb921ec99782f26790d9370ad926e32af28ac79792666372a63c6f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_22 : T1 0x1a08fc72379a0d9188a431e0bc5c ∧ T1 0x343208fc72379a0d9188a431e0bc5c :=
  ⟨ck 17 0x1472c1793a5272e31367c58e4c695ca593e11e5c69c4ce53955e2cb13b898d1d2f2932f15933f2a6527329c5e32c6e4c6c72365b99474ac8da4f165a3338cb5c971a9b91b1c8d87ca3c58ce7296b92671b2623bc68b32e51e919ccb3f24e273943d2d931c70e2b2a5bca6349e49f94e2a472e92f14bb0d956e1c666cc56e31a715634d2b946f25c69394cbc66593f18d8cce472e26c9794cc9e25a678734b28cdb3286ce31d9c6a6563395f, ck 19 0xccaca68ccf2ab2716ca65331b1b938ce572a4c717324d667a58cd23caa952ad71a66f03b958d1e54c5786cb298f917c99a18f716a39351e1cb2e52e5479875139972bc968e34e31b315b2a35a652cf8d869dc6934a4ee4e6516d8accca19ee2b318f2b65545974c5a87b92d19c8b96f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_23 : T1 0x243208fc72379a0d9188a431e0bc5c ∧ T1 0xd8a73281a0d9188a431e0bc5c :=
  ⟨ck 20 0x26727286dc8ce94f1a968cf0e658cb70c674678c9e5c5932e47390f91b28f26c34e7c662d64c72729b8cccab91935e0f3195c8e59c98786be4d1caa5726367139c362cbe25cd263a554e348f1af0d2c6d95729a5a4f16994f1391ce4e332bf1681f38d2c3d2e1b4e473c538e335478ccc6e4728d978c63972626fc4e46b3943ab0ec96571a38f22b9e351a33ce54a35ac9c63f1a587273166c6963b93169ca8f92b1938ccb943b78757, ck 16 0x1c7132ca34e4f386c59874e5791ccbc60fc8b3a473329364df15959838d8f0d39f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_24 : T1 0x1b918a73281a0d9188a431e0bc5c ∧ T1 0x13918a73281a0d9188a431e0bc5c :=
  ⟨ck 16 0xcc9b06f19972a91c9b19e2aeca6536949c7c66534a7138f991d158dca6c68cfca9272b1965662f1b8ce4a3b239e31c569c9bc0e7658d26d2c7c9659996318d1b1b9e51cb351654ece2a3d21e6d8c707b332aaf, ck 22 0x2cb519399165b39ca8e8d4e632d729c91e1b3caa2e4aab0e7954a52f1e1b90bc5b0e72664b61b2798cdcac364dbc3270da599936714e3386bc51e9394af28e58747338d0e783bc6539329e38b326c93b9792c1f2658b8d26bc83e72518deca594cb92cfc35458dc634f0ca6ce5793271b62c1db21b85e4737272a478c5e4e27e1cb0cdca9a38cdca6639c583f9351ab139706d6c98e0f60f931c9fc8cd0de65278c68f946571b18b13717e3131ae4c6c97c95c9658b78c592c665e5c631e32f3ca86794c36c3672e34c6397870ee438b6c663971583e547e16d323c6c9b2a4ae2f8c7934b1ac8cf24ec54e3c6876338adf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_25 : T1 0xcec73281a0d9188a431e0bc5c ∧ T1 0x19e8ec73281a0d9188a431e0bc5c :=
  ⟨ck 19 0x47a471e32b8f2a476c9a53338ccb191c79e5c4e4e9964d0e738ce1b271c3c9c2ec67954c972c58d9c983d87bca8cb90e7263e4727951c547c6395c4e2e5e1d4ca69c6b0ec2ea55f03e468d6c784adcc9b296994ce78cb1a72964cf8c53c3bc6952b59545cae1c69c72a3c6664970db8792b2b1b0e672939c933f94cca9c8e2cf0c679794c4e6c9672a39933e23c3671a64cce3e47199a3c99726399ca83cba33c994e58c7c68a73c8e5c5a46d655f231d93394b271cca338d9e34371b49b324d68f8cb52c6cb15b3926c0ece9f, ck 19 0x3d3299327324b999ca791d3325b24e78d31b4b159653c63a316b3c6316e4cf24e3c29da31ac7f196868f1745e439c99e531a7254f1c8cad963718e2c59dc62ce3790eccca6995b0ce568b8f1a68fc14e2f92c6e1b23e1b2cc65a2c787475c38b85bca8b659e29c9a7ca86e6964d31a978a358e2d7269e0d9371a5cc56b85c3d239937139c4ee343b2a53b29f2628db8d86a96471b38d8af26354e4cf07b8728cd972971f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_26 : T1 0x33f1e8ec73281a0d9188a431e0bc5c ∧ T1 0x23f1e8ec73281a0d9188a431e0bc5c :=
  ⟨ck 20 0x1528ada5c64e63653c58b672a31ce4b34e4a731c52e65792cc7c8b2b38ce54f16a71586cae2b4e3549b91c664f28e372662cf913970aca792cb64d2e53c65b1a5594e55b18e393e18dc696747c68ce8b41d9c3b952a3e5634d18d6718ec8e57871632ae5c8d8dc63e4d331b2cca89cc7f1a331cce4b991d64b2b263269f1964f16794b1958ccb71a5c638cda37299a4cd92d38cb2ccf0cf8cccc9b19f236532d9364d92c6c533b2b3265e51670e33cab18763e331686f2872d9e2d18e96c6662f19397925b16b18cdca69f, ck 19 0xa74538cf26ca92b94ac6cf2a3619acf1278c6ce4b18dd60f1c738d1973c4ce4ccce4cb3c69a4a71cab9532539e54b1b1b2b8a4db33957269534e39593931b13e1c71c2fc6698b4e4cac69e2cb2c395c7952c9c68b78c3b48d71c8d9ccc68719de5331c564bb189e8d3c5a16e4cf1338d13ba4c77158e334f8b31b2b198da9c9a71698d532b19e534b8cd8b2770e92b9336179e2c9b2716967194e99a3c0de839771a32b29659e329b897c2ab951b1997ca5338ce49e4af18e34b913671c70ee5378cccb1933c4ca9e9963562dc964cc92ee11f867713a2c712e678d263c5a61e6e535463cbca9a45b0d9e34dc8e92e52d38e5f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_27 : T1 0xcee58281a0d9188a431e0bc5c ∧ T1 0x3489e8ee58281a0d9188a431e0bc5c :=
  ⟨ck 17 0x52c1cd1ae346e34e2b3718e94c35c725985cc79729967c6638ac99e2a71971d8d2d86c5b93272ccc66c63c394fca94b8b467232f2653e54b22b949cbb1365a33b8cc9938d167caa5a353c1de147c96c968b4bc598d8cfc98752a4f1e56438e0f0bdca9e2b1c995728b3c5c985fc6a392b1e2d4b89cb8729c678ae4672c9cad1998df, ck 12 0x8ed1c955b2a8e52729f13897646e57231ac72a6715678af⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_28 : T1 0x654489e8ee58281a0d9188a431e0bc5c ∧ T1 0xc9054489e8ee58281a0d9188a431e0bc5c :=
  ⟨ck 17 0x319c38e4746e32e1f15530d9783b2f1899c655373128f6678c653d13989f8acb371a8e1d165e1b166789d172596c3e31cacacacaa6f238cd8d52e60cb6e9551a99f, ck 17 0x119955c8b9c693725992e52629ec3999726f239a527263f239472a3b199999e2ce4cc9672a70e5b8a66b33c25d94e32e4cce36546b1b951ac7391d17437328d9791c368d5f268b94d3279315ce28f0f07cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_29 : T1 0x89054489e8ee58281a0d9188a431e0bc5c ∧ T1 0x3411e8ee58281a0d9188a431e0bc5c :=
  ⟨ck 19 0x2a7263713616e671a58ce4b274d326e51cb2f2959364ce32b395499cc9b8d3714e662c794c9ac9f18e6330ee439c995cb86b29cb875c993a4c746e478ca57287764d2ce2c69c974f1638d2e16ce61a35c8e6e50e3c86cf294a73872cf86c3718d8b2f0eca958eca938e4f1a58b794d2a4e7172961cfc391d8d558d332e339332c3971a567925c97198dc6a5e456d2a358d5cb2a98ce5672a8e15b61e3e2d267195971a8e5664c9f265726965654bf, ck 22 0xa66c69d22dcca718d641f3199f2963a5899d38717c94e562c786ce49b2c999ca3337253ce438e71a2c69e2b78b32ac6a9c2ac6d99ca9394e372526cce54b36532cbe29c64ab3715959963471b8d93716672ae4475962f28d1dc93964cf294f251e2d8f94a5662af4a9694fc68e317253ae34359c69e51c6394af1a714d8f92cb1c3b19e354632e3c994b2b94f232ec8e2bc62d98fc8ce586cb89e30d92e5cca39352e3e1ca668d72b89c718b70ee54cb2a4d99c72a6559649cf0b99a64e7189e785d0ee1c659c999c8df265878e0dca3791692ec872e34ac5a5c65f94b91b1b18f1a713c61ec59637866c68cbc9b923c61f1f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_30 : T1 0x66e411e8ee58281a0d9188a431e0bc5c ∧ T1 0x46e411e8ee58281a0d9188a431e0bc5c :=
  ⟨ck 17 0x11c8c738b4787267322b26e361fc92e4e2713ae4c6399b1b9318e338dc99c9a70e8d1a7392f156f16363395391a71998f395172663371949e1f9271c8e7259e2479c6ae2653726716672666f11b925e1e4cc38e718764b92f958cb4a6563c4e63952b25797254e597945c8dcb1c961dc9a7c6647871caad2c1e1be31a3f163645e4ce0f0dd8cd8c5b16c9f, ck 18 0x132ca62ce516acf2391b2bc3638b39c636326c993c96347e19e2b9338f26561d8aac78ce5307a35cabc3925b2939972396e58c96c8be4c5cc6c95b266b8a4f0de4cb28b3c69c69724e39392d2e2b2bca1e2d92b991d8cde1c37219e5171e32d2ab26ca63396f1a872f238e2675319f94a69c6c9a1d0ced94772694ab2e49cabc629cdc56634b1dc938749c2758b7933e1c634f1b29a660dd7146b8ccb58d29bc5a5893d178d15c6b85cf2966632c70ece32ab24f86c97919cccf2398c6e64f29a49d91b1e52c8dcabf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_31 : T1 0x1a0cc058281a0d9188a431e0bc5c ∧ T1 0x64d3720cc058281a0d9188a431e0bc5c :=
  ⟨ck 20 0x721ecc68c567234cb97952b26d2ca658e4cd1b1c9bc6e34c64ec96c597264a9dca94ac96e5592f18e64b91de2561add27185b3f0d68c672a6c1dcb0e178b95171b9525be487c6879c9c6679519965a5cc68d95f163893e3954669c97171a694ce55e1713b26711e58736c65665e264dc72b0d7278372a666c671b194fc66387236d19791939c69c8e1f46e4c2f3298b72935c19c4f98c5bc3695e32cc9b1970d9f1265e31d1a9c531e647c2d1d9c8b1ce4d18bc67e331c599630df26a518e57654acf9468da38dc59a658d71a2b89d8dc594964f94ce7c949ad187931f16728b38b2ccb95e2927965c392ae459d23f24ce79472b3269c9aca3a3e46ac653f, ck 17 0x1349a5726630db1b839724bbca658ae4678b2a9997394cd86cbc5938e628f2ccae465d2b86a972719e3c68d92b94e332e31cca99f09e1e1acb4ae13c3718e7385cc9c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_32 : T1 0xcbc4d3720cc058281a0d9188a431e0bc5c ∧ T1 0x1918bc4d3720cc058281a0d9188a431e0bc5c :=
  ⟨ck 13 0x52cb2a972665499f18ae4cd23cce529cb1f0b956265c6e39517c8e5991a7585b8cb1f, ck 20 0x46b18ba49ce2c7ca58d9654e2c966678c4da5cab95318fca650db2c69c69e560e375c91d1b94d25ca78ccb1971a794d1dc66538ccc5b8cccb3945f252ca71e332c9e4a72c8a6d654f1472d8d794b2cc6c664f136535c6591e1b8d721b8cae794c8a9c6e71b38b4b23659caa622e7963299f0c764f29965397199e2b0e63957225ce5267c2b2e3ca923b0e1c7ae45c3b1b943dc8b38b3f21b871e34e54ac78d4993caa2f2b898f18cb25bc6e43c37199c5a99e55171a9c671a5671ae2cc58cb93932bc696718f19f163878b4b8d271e4c9964e3726b0f28d8ce38b3e1b3198f2978cc8f19a6e45c6b1b2f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_33 : T1 0x1118bc4d3720cc058281a0d9188a431e0bc5c ∧ T1 0xd2a723720cc058281a0d9188a431e0bc5c :=
  ⟨ck 16 0x2c674962d9c56c6546cac6664b5c53e1b2b1b1f123b27326b930dcb85ccd1a7c4e362cc789acf1998b2c79496559e316d933193c338c7b0bb23947967139e26c69c393ca3c999729346c7c51e4cd26725fc8da45ce47361c8b6370dae47262dcb0ee49c96965c3678a6c7296362de27271c5785d071f07c6661f1972633a6f, ck 19 0x5265c0e792da326738cb52c69f198e0ecc2d94f306d66637899729479b1a368f89c64dc35c65f26a1cb0d3e538c339ca64e1f19e4a5a61f8746393c8e272ae5f23999654e1d1e0dc5cc6539e2cb168d99333c664f10db45e5f0d8d85cca72713633e523b952c36358f166378971b2362b2d91f92c9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_34 : T1 0x92a723720cc058281a0d9188a431e0bc5c ∧ T1 0xcf4723720cc058281a0d9188a431e0bc5c :=
  ⟨ck 19 0x5166cacab0ccace1d3c3690de44f2e3c2b90d973865ce2d4c8f2a958cd8cf3932367318e55c789ca39c966f138ace551ac2e31d935c671697874b47ca94e31e4739532ccb872972b8d2c3639cb931725b198cbcb86cb265c57323f18d636333939564c595b4964d95c69651ce34e533e4c3b195b238dca5664727393714ae996567c63994638f1e5924c6e79171639665338d71a9663e1cd38cc5972a5386ca9dcaa351cf92c954dc9671a19e48771c6794a6fc68ea471e1d8c5c8e9c695c318fe5261f0eb2564794f945a37186ac9978a72a78729f0d8de2b3252ec9a1e9478c9c7c663f, ck 21 0xc6c9c658b8dc7238d32f1ac96723946738b4595c78a3c58ee32a50df247e2cc9594b8e57274336938ce52ce2b46c6b17267954cf86d1a3659c8d25c9cc9ca5e34e6718e53f23319e4b2ae31cd161de4cac39b91cb31ae527272c8e3a5598de4564bc6bcaa38c67934729e33945b1c9a2b96e4716595c534f94656a4caa772c999936552b95ca96536662b2cafc69a4719d94cb339634a4eb2c6a53cc5ad92672b1e35472ab49aca8d9c655e2c732559653c93a39359595378ac66729c57c5587592d3865cb8d8c5e551b1ac70ce51762d8b32bc2e6362cf8b23999671a728e9319f95519932d954e72966ca5517b079e2aca63c3933c98e31cc95bc972f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_35 : T1 0x8f4723720cc058281a0d9188a431e0bc5c ∧ T1 0x348950c058281a0d9188a431e0bc5c :=
  ⟨ck 20 0xca564cf1991d8d1cf32a391b39671a56455e54970f8d3370e532b8b4678cc9b29672c5a78b0d955c94e1ce72639563e4cb27390cec36ca593b871caa1e4e19bc6668cd8d0df161d6361d2bca1d99897c6a6346cad29b18ee52b1b23b28de3789b172ca8e1acf1963965933c6392971bc8b387176c8cca51bf95319663caa1e53ca9361f0da4de2ccc6ca8e1ac6e1bca476558dc995363589c9b83f94961c738ce517c9999395918f707278e54be2cc928d8f986f2a3466678b94c738634e5f0acb654d879438c7c965c73c6392c379353f, ck 17 0x154564e34a746cb3c3686e2ccc67c8794ba4e2b4a9b8cf262c5b3c4c9ce3991b0f0b3e4667322ae8d3c6395873e4c9f1998ce53439791cb2ce3386a356d271b92a3cc987e532c938749f13acf262c5e30f0d8af8c39c39ca9b893b159c992be1705bc3538d71a6473a32967c39591a73e1b19c3a36726655c8e5665e49c69c695657198e8d2bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_36 : T1 0xd824848950c058281a0d9188a431e0bc5c ∧ T1 0x9824848950c058281a0d9188a431e0bc5c :=
  ⟨ck 14 0xc3e238f26f2538cb330ebc0dcb0afca52e29cc2ee4cca3637266f19632c2d8f8d171c1b8d16f0b9b90ce359c9c1e51ec39bc338ac99e30d9c69e2a34f4566f, ck 19 0x52cb0e47932bc59c4696c639339e0e671953938c7f14ba31ae364a8b197c4b3a7c530b732c8e791d333299e51cc663726e464e33871f2698d724da35e346ca9973c364e2d8c9cae15b2961de4d32b498e561b1971e361bca2d96370d8e4cce365c8e66e4ac55b18ab1f16a1ade498d86f19393c4ccb94d90f87929f163992ba54b5f1247e319e31e4e19c5c664f2c8d991f912e6c65cb2a1d0de71879479724764b8cbe31c318cf8e49bc963ca3638b722ce61965f95487487e2cc9bca94f19665273c8e61cef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_37 : T1 0x18c5404848950c058281a0d9188a431e0bc5c ∧ T1 0x31c0c5404848950c058281a0d9188a431e0bc5c :=
  ⟨ck 19 0x1164b466ba51f193719931f327164b8b91b3392b1a35d1a6466cee498e6c6c8e72a38d392d39378372acc3b279345ca9394bc81f8f2996567c68d39361ce4b165c8e647e26c5972e3469f0b9a1b8ce4752b8ac9cb93164f0d93e5332b1c6794ca70da2b9ce2c6c35c98770e66c96992f8d4c4f1ac66a5f0b2e54e394cb2b9532b305d8bc637864ec9cc965e43726719caa59971637298cace95e439723c6a565f, ck 18 0x44dc6c62d2ecaa5939ca336296d2e4ca8e63cb16f20f89b2e364e472731985b18f8d632c7e5272a2d8cb8b1f866c8d91f0a7c8acba2fc398ad8b9953259ca78c72b38d46cb4714e1b665c38d4bc69e2b38972c65728e89cde318f2598ec9f258b38b1cd1b2e1b59343c55b1b94972c62e3363729a3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_38 : T1 0x21c0c5404848950c058281a0d9188a431e0bc5c ∧ T1 0x9404848950c058281a0d9188a431e0bc5c :=
  ⟨ck 20 0x550bca362e3632d345a939e4c62d8d8f19a994a9ce1a9d8d33c69c68d38d3e52cb25872ce1b1f23e3168cf21dc670e65456d38d1b7c38d8c7178b1728f153e271b863a8f43662f166e4cc8f2b92c5a93936725a7ca38b9338ac746e336549c7950ec6c99b25b8b325cb1a594abc51be318c3e37239c59e33258f48cd3396f24cb9293d1719e1d1a394caf0e57131e565c583c7e49c5b1b8cc58b9ca64f296c5c9caa6794a1e2b2f28b4f2f, ck 17 0xd27271a58d64b394d1cae0cce4761d1f21e4dc593932f89a65d3c398d91b336327473297ca966526cc63378671711e3b23996332fc1b952d2a78761d26961f87270f1e13699371b19c5691b1cc9e31cf1b9258b730175e56c8d1c5b2365786c71764c7266711d877f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_39 : T1 0x6912e150c058281a0d9188a431e0bc5c ∧ T1 0x4912e150c058281a0d9188a431e0bc5c :=
  ⟨ck 16 0x32639714b964c6714f718ce5394d372958ace515e473867477264ccb38cc9e1cb5c95632e3319e46654bc3471b1a79e478c66c2ecca59c38e4cc7719658d64f238d23fca98738c395ce498bc36f198d8cace4cb25b633312ef, ck 18 0x2b198b3875c64b38ae3ca874ac972e2b1730a7e332b0e3386f1a8e87872fc1c653b9333925c9789c6c596558de51b18f192cb93c68cd961d0efca91c63330e7c1e1d8bc1cc67a58d46bd128f28ee49be47187e4c994bc58b4e35ca64c97919c9678c65e3172991dc564fca64e4b8d329c9395e529b952ab719870e5353e0e8e53c3e343b162e378c6d31939519f2aac65fc383e1e3316963672a6345f13a1d16be4a39970763ca1caca9b1f2439e12bb8c6dc53a1d272b91a729e3ca3e299b0f435c58c63c6b8672b4b29e298fc3383d8d6c64789bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q1_40 : T1 0x6902e150c058281a0d9188a431e0bc5c ∧ T1 0x4902e150c058281a0d9188a431e0bc5c :=
  ⟨ck 18 0x5168b71c5c6982f4a53f292e343b873c66998e7292ce4d94ce4cae1749c7c985b295e19ca98dc66789c719c8ce68d1cecaa95ab8a2e5c9c5b07938b1b1af23b84b3ca39a637299ca4b728ee52570e8cb2c9e72669c6a358df0c7931e465e2d32e167265965ca31e594f1367c92e31999e54c3659794671b29e14e1f18b2f2786cc99c66570759478ade16b2acc79434e5394f134ae570e3387c8ef, ck 17 0x52c63947c93338dc8b87632c9e523e4ac6b260f71278c70fc9a4bf1435c9b11e578d2712e227f286a5e517c9661ce31673c96467278e23970e32e4f3ca63a562339e4b2f8d0e9a1b8af163949b276273f072e2c79313c786ca97934987c665198fc5a654e78d2366b19b12e9531f8d495867d1a65728e4717f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed1 : ClosedState 218 (red1, blue1) :=
(br 92 (br 94 q1_0.1 (br 118 q1_0.2 (br 115 q1_1.1 (br 121 q1_1.2 (br 130 q1_2.1 q1_2.2))))) (br 94 (br 52 (br 74 q1_3.1 q1_3.2) (br 72 q1_4.1 (br 132 q1_4.2 (br 152 (br 44 q1_5.1 q1_5.2) (br 142 q1_6.1 (br 162 q1_6.2 q1_7.1)))))) (br 120 (br 118 q1_7.2 (br 124 q1_8.1 q1_8.2)) (br 134 (br 88 q1_9.1 (br 100 q1_9.2 (br 118 q1_10.1 (br 91 q1_10.2 q1_11.1)))) (br 138 (br 118 q1_11.2 (br 88 (br 74 q1_12.1 q1_12.2) (br 100 q1_13.1 (br 91 q1_13.2 (br 115 q1_14.1 q1_14.2))))) (br 140 (br 118 q1_15.1 (br 88 q1_15.2 (br 100 q1_16.1 (br 91 q1_16.2 q1_17.1)))) (br 54 (br 98 q1_17.2 (br 122 q1_18.1 (br 114 q1_18.2 (br 130 q1_19.1 q1_19.2)))) (br 52 (br 55 q1_20.1 (br 57 (br 104 q1_20.2 q1_21.1) (br 63 q1_21.2 (br 65 q1_22.1 (br 67 q1_22.2 q1_23.1))))) (br 40 (br 57 (br 98 q1_23.2 (br 114 q1_24.1 q1_24.2)) (br 59 q1_25.1 (br 61 q1_25.2 (br 63 q1_26.1 q1_26.2)))) (br 44 (br 59 q1_27.1 (br 61 (br 72 q1_27.2 (br 42 q1_28.1 (br 36 q1_28.2 q1_29.1))) (br 65 q1_29.2 (br 55 q1_30.1 q1_30.2)))) (br 48 (br 65 q1_31.1 (br 55 (br 38 q1_31.2 (br 47 q1_32.1 (br 35 q1_32.2 q1_33.1))) (br 57 (br 74 q1_33.2 q1_34.1) (br 61 q1_34.2 q1_35.1)))) (br 42 (br 72 q1_35.2 (br 36 (br 96 q1_36.1 q1_36.2) (br 80 (br 24 q1_37.1 (br 28 q1_37.2 q1_38.1)) q1_38.2))) (br 46 (br 72 q1_39.1 q1_39.2) (br 72 q1_40.1 q1_40.2))))))))))))))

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

private abbrev T2 (z : Nat) := C (follow 9 (red2, blue2) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_0 : T2 0xd8a6d5e ∧ T2 0x1b918a6d5e :=
  ⟨ck 13 0x4674a5c5a5634f1a46d93932ac96e2c9c96e0f2b3c383b9631c719e1cc369e0f31b7, ck 17 0xe5cb2ca54e3c6938e3c94b99c4b29e3633652c72cf0e98b39331b98d199e551cc9bc0f634e337159a64b86a6c362cec6e4b1ab178cad16f1392787338cc8fca6386d4ace4176721bb92d2b19f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_1 : T2 0x32a3918a6d5e ∧ T2 0x22a3918a6d5e :=
  ⟨ck 16 0x98ae53272e4b1bca59725986e2f18e4d89cce331e33c64ce49e32718e719392f259c8796728d8ca8f83d93472f91b292d94db138b794c9cb299aca56529786cf239393e546b0d947ca7c8d2e4c78d915b19723b15e1a98dc98f0e4967e31897ca3c6398c729c7e1c6939337165f, ck 18 0x2cd313998771632e1b3929cb31f266364c6c5e332792c7ca9394d9c6a34cb392b19ca67238ce565e34cc53728d9349b8b7930d6e5464dc8f2e4c99933c98cf29693871f2938e2f2867e25c38b93c998e6378d1d238d3caa58d992a678cd7952ccb271672698d3358c685f899d27c66634b92d728e91e5319d9539ca1b927619e47f1a8cc66793169e2c61e31f1b92ac9c63c3a8f898b728d691dc1e2f19319be3334cc64e392f0db268ce365e49c96a3c939c89ce3939c65a4d9385c97c5926ce2738c732cb2b8c33af8b1cac2d8f166527a65c8ae4f1693654b6364a6cbc9594ce4a97f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_2 : T2 0x3609dca86d5e ∧ T2 0x710609dca86d5e :=
  ⟨ck 12 0xab51638d8dc339a52c5b3951a59f0e3964ec538cb638b7, ck 16 0xcd25c1d1e6546f1361c9e31e47533c8d68d58b39725934e2971e38b4f194ccce533934c69c6bc6a58a71b394ccb2b1ce551b8ad3c98d8c723e1b1b9327949b329f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_3 : T2 0x510609dca86d5e ∧ T2 0x33f1dca86d5e :=
  ⟨ck 17 0x3529639c59c956371938c9f2392ce35331af0c93e544f8c6e55c93627393872c7309e5e53256c7932ca937253319e1b2b94745e4c71c9c9b1f0da49f199f29a94cae4d4b24cbb9315734a964d655b1a570c6e78c98f23633c8e9c59a4f231bb29392ce4b1cacbc587a58d3e4ac718b95c8d9c3465e552a72a5c4b9e4b0f3ca4e34ab89c69dc3655f2a69956533631cb654674c6958673970d9a633874bc66e4a6c729565926788dcb178cbc96599728b9e354c398f264d8b7295b24d96e1c9d23645f7, ck 22 0x52663c3993339c62d8e471e4e4a3af29a594b31b2e46b1c594ccf0be4cb32c4dc92b39c358d2b1b8ad5873ca58fc689ad16565cae4a67194b64e1acd932f1a4d5e18d671a6367ca4e3992e52b1c78cc3673c8599729e8b2d58ca3c68e71b8b50cb971994b8f168f92ca933c66370e70e379546c31bc572e0f29553b16c659363389b7258d8eca4ad3ca64e3359271b92cd8cc999a7e263c96635716ca58e32e4727c55938d1672b3b1a8b653c52a8de3634c6e2d7952b19c93b1e45c98f254798f2392b8f299e1c8dc94e29e50df158ec8d7296a174bf2a58ce38acb1b2b92c5b11f28f9526d238c794e1a73f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_4 : T2 0x6863f1dca86d5e ∧ T2 0xd04863f1dca86d5e :=
  ⟨ck 19 0x111cace5c9c723728ce31c7951a4f1ab191dca53392ca786d1f2a2d979455caac98f29a3c38e34b25e32ce5ca49e3872d959c98c76578732a9671a3c53a53f2472b2b916b1b2e1b31e286739ca9365709d3a2f2647637923394b395c7119e8cc69f8b4c4762dc6728d6327634567e34933f28e594b91a3cc6a958b31bc595e546c58f0f2995635338b70e4f28b5e296713caa7ca1c6e335933318d39e4a56c64e8cdc633994dca9635791b1b13a6cf, ck 17 0x12c39c3946e0dd7247c3665719c98e0f30cdb92a6672a9a5378d29cce319cc99599c4fc338e2cb646d1c61d5b8b62715cb0b959e52998bc63932f19c86ccfca8c7a55949cb1a9ca59ce32b2b44d639c713b19a72a92da538cf9531cca729b0ce94ecaf0e38786c5c6d9352b0cae5e5446b8d36713a370ce58b3e3324e46c7ca338e54b707b95523339362f12e63f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_5 : T2 0x904863f1dca86d5e ∧ T2 0x372970a86d5e :=
  ⟨ck 22 0x3b263879647c31971b8d94a8dc6b3ca96385cc6c6b8d6547266d8b321cec9a6e34727c6a33393466cc5a3cae4b932e534cb1b2b2ae3263ce4ccb1a3b2a794738ccb13965c5b2952f19c9a5a58b33caa1be35342f1a724bb0c74a9c791d92f25471e333919cabc9631b4c65ae471ae2c5c9bc9653872679549e2f93348e98c9970fc4e4e58d0e4f1a35e331395c66e2c5b293c59f28cac5c6a79531b19794c39f15a8e339524f16e51c573951ade4a1b1f2179166cf232e987372aa4cd87794691d89b2f28b965339c3952a3949f2a78d1b93327f, ck 18 0xb9c3c99c9c99961d70d8b1d8c70fc393a538c7c6636361cc9e3271b8b2d27c8e2e4e46ca6577261c5b4e46719f18c5c99e3457316b1a32eca4738cf94b1c9e334d2f139626cd934963cae43c6c969732b8b25c6e258d8b62c7ca37199f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_6 : T2 0x69472970a86d5e ∧ T2 0xd489472970a86d5e :=
  ⟨ck 22 0x2386ce7072bc2b98c9ae1ce3c18f94e2c7ca4d86d5651ccca3631c794e554b4b26f1a392ea32f2a331b946cc9be34c4f1c653c65953ca27297631c3c78dca1e4e4b93895de54b267199c39964b5c3998738a9d22fe4a59c8e5c363372392e271fc59932786c74e3653316994cb6729a356627325e33c94e58d8b2f8b235962f195c5b2564d655f28d29c1b79458d634f8d2d165c6e329ce499c63caa35ca3998c9ab92cf298e2cbe329ca8e633caa8c789b29bc993f0e398745a726478ccbe4c59b29729956652f0cc6e64eca59e346716c93a718e9e4c3b2b1a94ec6b19a5f, ck 15 0x49664ec58e39647330eb872c3c98dcb8ccac69bc98b99331e347729950f26c39e2b38a71a9597c6635836c6ca578a732c667236a3716378d21f28d658e2acac6f1951cadf196654b265a5652ce5c594f8ca4f1e4665c6a3cb2a6653e32cb31395c67196394e2cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_7 : T2 0x9489472970a86d5e ∧ T2 0x334170a86d5e :=
  ⟨ck 19 0x4d29c719c56b194bc664e36465f28d1e556479326678749af0ba645399c9ae23b29cb06b790f4cae472e48f4c34e97924dca5c2e4b672365c4f83c33b329671a8e5ca9952c9b2595798d7923718f233391cb1f1a359391d232ce71b83b19cf295948fc691c6793338e52c9e2c59c3ce1c3b2a5c39e31cc727f216e455b2a4f932cc69b91c3a3478cf1538cbe2c9971a1c75e519716964cdc63c98b388dca3f28e4e58ec998d61ae326de26b272a938f25ca4e48e9c3e9272d18be2566365619dc6bc3963307e2739f, ck 19 0xe33191b3e43b9932374b2a392b8f0e538d72558df1559362c6971ce2c5c578d231e72ac87794b1c3a8c734c79433e2f2a664ab48e5cbe552cb19391f1a96356327328df286b2b871b4cf16364c78cf94d219f295338ccc8f8cbcf0e4e478cc6d0de532338e31bc792370cf1e52c363392c66326fc6297362d1b8745a6c4e4d7e3327262d49b95331ab0b64fc38cb1cac72c5a8f19e1a5c6f29646b3836577ca9638d94d2b38cc8bc3b192cf0b38f8b1ca878a719b27c61e33943e32cf254d96388db4678c5b2c3f8595994d9728af0b88f8d22f8c9e4b2669cca933bc872a76549c3e5331c99cb3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_8 : T2 0x66034170a86d5e ∧ T2 0x46034170a86d5e :=
  ⟨ck 17 0x351b2b2994d930db29e31e352b4b952c78c99c67298da725c6594b7c332555e3456e1c85f11dae4b1ac4e19dca4d94d8b4f91c3a34ec6933991f28e5f2456cc87e171c36d8cccb13933972c6c87397239e516c31cf072e4e78719d2cac564ce2746b647c65465e53316ca39e4d87c96a2d0ee29cb964763274b1fca994b8b2e3264f327259a4f9251f2371a4f8938e2cf24b98cf199632ce4cbf, ck 18 0xd2c6c65c5955632765333951c994cfc6a31acae529b16e35172aae4b4ac6725935c2d8c6f91638dc687e46665e4b1f1a654cb4658d6a46969f164e37836661b2d8b2bca38d8cb46b38a95ca367c19eaa57874ab2ca88dce1c68b3e372362cae19c6bc296cce19cb652cb28dcb28ff252e174aca9e519c9b91cc7293b198dc39e2c86747951bc872e4d32b2aae26ab25ca719f29385cbe47263c5582f1d8cbc65916b2e1b2f2aa528dc59e4b1327cc699e46ccbe21bcc4e51cbc6aa4b1e33f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_9 : T2 0x19fccac85e ∧ T2 0x3391fccac85e :=
  ⟨ck 16 0x4cab2ccc8e362cd8d64c9f079944f2e29ce4398da76533328cb65392cbc478e72662fc99339519d878cc8db29a54bcb94724f278b329c7c955930ed8c78b52664be2994e70e3c994f159e50f326c9f2658732b954986de2b4b18dc99718db8cb194d6571f, ck 17 0x33c5a718ce328fca4e599645d863c9e0d2f32b8d8cc9cc629cbf28c3e361bca98c7265e3331e2c5e0bcb1a5c3bc98e2c6cb1a267794678b32c64e39791c5bca9591acb8b23b1ce2b51f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_10 : T2 0x676391fccac85e ∧ T2 0xd0c76391fccac85e :=
  ⟨ck 18 0x670d29f18d38d2e728bc98ccec9a38e4dc658b1b1b9514ce2ce54f32a3e4acb0d8c772bc69a2c7946c6567907964e2d3c36639cbc9649b296d24dac56f1998d4786d1b2a78c64d9713c536726c7c965956459e54c9cc634e4f8ccacb15997499c99662c59f89b23a94e53c6963e198dcab2938de46c53936c6631e35f, ck 17 0x4b1b21e53c31e394e539329ca35c64e7c9a654cae4cab14bb19a59e51d29c8e711dca4b2e52e5633f1998764b26e28e4caae4f11f8a3ca6578c1dca99b135958727f18ad64d874b92b13acac9a9933ca59f268d8d8764b2715a7239f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_11 : T2 0x90c76391fccac85e ∧ T2 0x3629b0cac85e :=
  ⟨ck 22 0x364f5270ec48fb24d8d29e66549cac9a4e795496b199726339ca67ca457919e31d82b7651b3c5998b932339cb8b4b19cab95551e51c572b238e95b18e51c79b8c6c579319a333a3c39e2ac6c5c8b0f6530fc5b03765173e5267319671638f2c353c8cce2e436d946ce319c5ca5972998c9cf26b92b2c39c63e3546b271b89d171f16a3358b953946b647171993729ac99e2b1b2719a99c6e532b278d17ca4ad92b39e46ca671c6a98b7186dc92b61cd8b29cc3637c59e549cb22da4c6765371b88b964a7711e58dc398b719127971ae35525cb91e4cccbf, ck 13 0xb0f159953c94b64d1a3b8716c99978b1bc5933938cc65e3329b196ca5959f198e52723b2e32cf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_12 : T2 0x654629b0cac85e ∧ T2 0x454629b0cac85e :=
  ⟨ck 15 0x2c6b238b1678d71aa4ad8d9467233e34c70f1e33ca4e61b319b991c7ca8e63478c56e3465e32734a2b63c8db8728ae7294f896c5cc56c5c3bc9934b4ac999a3364d9c64d9e4b163d239e51ca370e2db18cb4e7185ce62df, ck 19 0x71c5ac0fc99994748dca3f21e17932964bc66591ce4c78e51ac9371f893a192f89d0df03f1a31e594b16af198d9392b5e529c636c4ac3e4d97165938b1cf0cb29d2798f94acd1994f0e70cda337c1e536592c5c3b93264f1c5e07e4c728bc98ae49c56693f0e6e47189db198ad29b39331a7168fca9478d72a86de51b3326ab2361c57961e5c932b2bf288f1e358d2e32c9394d3c3958d2ce92cde34b1ca794b923c1ce5ca31795ca8cac7ca59e51c390b67b164d89ce43cf1a6c654578d46fc5a21f8b59925b2a578c6c9665c632c7932e45971f8cd496a8d32a78d3e52b0db2664cf251b8b64a9f2b934cc2f2659729668adf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_13 : T2 0x32e1b0cac85e ∧ T2 0x6542e1b0cac85e :=
  ⟨ck 17 0x19931f1a1f268e4dc9638cc6e1a724f9263f2a1ce4a59d91c6b19c7ca4b3c38b394b1c3e0786f198d2bca6595e2631d65e3517519f16a66595453b2a2b671a473b18de26cc71a5732a672998e53c9938cb8c6c36c359caae4c9c59f8ccac96c9633c4e397263ac87658d2ccb2f2346b8d46e5c3694e3c2e38e52b1b2ae45ac9f94d32c99916e2cf11aca6ea33c6a2ccf931cc6ca3b11ce58f2370cd953994cc7ca4b631e3c646ca3715995e52b32765f, ck 19 0x1353072ec39ca6728cd72a6594d8c78ccaae199e515f072e60e65cc6ce1d16c26de1d253938f1a2e65951ac9cf078b61dc6a59346e1fca58d2ae58d32b1b2b0da4672f87464e65c39ca711c79c95b93166c5a4ce4f26591acb6670764b2e511e72b0bbe554c68e4727c94dc3867ca394e24f7264727934cb94b3167e54c2db0e3a932f1a62f26991f2954f8cc67263cb11e570e934c4d9cb8b2bc69663478b30b9792e31bc58cb8798df15a31cae4b0f62c3653316f1936e5293a5b21b95c91e349b970d664d83c53e34af923d22cec56346d9c729938a764f18dc38b9e4d1a4b1e5c38e3655ca631bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_14 : T2 0x4542e1b0cac85e ∧ T2 0x1b1548c85e :=
  ⟨ck 17 0x2b4658d931b9ca53b187a471339578d24f2c6b98d90cf1e4563733c38c8de238bc1fc365383e4c3c1f870f2999e0f4a98dc58f2596592d29f14e1d8d1e4d136f8d32997193c39c93952b8ac7c68b2e34b8d1cf948e933c9634e274f18d8cd2a9b7261d1b93343b2bc59586d25595e519cab94ccad0efca33953958e4e48f1c6e1b14f9352669869cf065f292b39526c6b297c6692b2b23791b2cf2879319790f178dc4d9931c78ccc363e0ff, ck 17 0x1532a965c2d8b31a7970a3759133b1987657239e4b273ca6263746ce4ccbc2ae1b329e531c66478f272f19982f4b3934ca8677863c9acbc6a538e4a6331be0e9ae447c2b8d4e472c3be45c3c39a4f15874b8afca546713a25de4ad278c578c978c71a39479875c8e5671569ca5694d926f8530da78bca72f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_15 : T2 0x35d31548c85e ∧ T2 0x6c65d31548c85e :=
  ⟨ck 20 0x4b196d158c6e630f198fca638d0d5b389ca793433b26a2cf1aa7954a3c69957895a5c63727951c6a5c99c9a2b6532d9ca99f1623ac358d4c965d94d3466e33c68ceb8d26a1b61bc64ce3caa8e1e334a57e34972a89d8b2df0d1b2b4b932e1c9e46b0f19e2cc5b25ca6338f8c75851d974939b83c968dc3399633f16471e29e19ca87cac19cb32b9952be34718f324b9652f0ae2b68b8762a731a69c7c9392c792a664f18d9e51d11ba71b84f2c972664ce7c646c9ae364c7e486d2f227ca663e334a2e4d8f29c9656a5717199564b32b32e4b1e4f26354ba2d46ccc699e4c7c660f2ce4cccce4733ca8b2c69f954a9585ab939c8ca79585d1bc8e71a92ce3f, ck 20 0x71c69c32e47a2d12e2d1e4ade591cc66b8d349a55c666562f23a52f268d85c9e53949b29ca3e18f2be1acd15719e329c38d638cd91cc791bca631c7c995965a5378d54a4ce7158ae3629fc94b952a633994caf2678b0ccf2c3726378687632f166ca9959b06dc2ce554dc58e39c8ccae31b49f8ab2b459e196718cfc58765273a1672e4d8ccc5a4f8d931b1cb25ca5c6368caccb7932a72a63672a46d638c73c9923d3b945c633b90b31654f8707d2f285b5c38d8d927f138d38ad270d1b25ec98f8c933c98b87787156d0f899d2790f26372f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_16 : T2 0xd98c65d31548c85e ∧ T2 0x998c65d31548c85e :=
  ⟨ck 14 0xb158795c6646d86c37c6a595949e43e346719e4b2c6718e38b19794f954a562f2a4e9478c9cb718ce7c3623d6321e1b9cb238b963e4b239c98de349c567078e6f, ck 17 0xc723c6c8d9470e93f21e58e34c73c87a31b386c72c94e7c54e38b1b18f2783c670e364d1f6163ca199ce346bf236361d39923978ccc9a3592c6b3c32c89be4f0ae545be0dd2c9c949f1a39b22e89cf931b329c64a792370de49cf18e354e21bcc53195fe332b1a4f21ce4c772a630de4b18e13cb8b7299c39f198b95272c8e2d78b2e1b0f2cac66197178e7e158f1c1e4c92e5e338cf18e31e87589d18e6e1d3894c73c699ca1fc655436c6568d4be31995ca3f0e83e1cc67946ca98b78d0dc670e3b91b17458b7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_17 : T2 0x332a6148c85e ∧ T2 0x232a6148c85e :=
  ⟨ck 19 0xb4a97344e6722c9998f9863d234f960e75099b91cf839d0e95c6f23aa3870db8ab167c58a7392c5ccc3962bc4ee330f0b2796313f0e1c5b94f947498c3e3b269b2f186e2c3d0da63790ec2f28b19c7951be43387c96a39534f8acac5cac2b9572c38a9c61ebca8cc5b96469c99cf948b63718a773c5a49e594745a4d0f2dc372994e32be4a72a3cc38d38b791b18f1719e27270b86e53c91d964afc8d1b9654a61e78e271b1e4d2c2da1b4d78ca374a4aa3ec6591b9e45c4ae36370d8ce391785d3c38b691d2bf, ck 19 0x4686f171a2d332f23962f131e52a918ff165876338c716e1ca7258e3c6a47ca659197905ee355e4707a72586f06746e6362c6af24768783c3cacb19e32c63663c5b24b67c651e3645ce2e4c6cc9cbe55319365b1a4cb8a71b193f12e525f21e2cb2de51707ca39650d7ca4d91b2bf150e4f8ca5e3339272963c6a528f3e4724ae8e4d1b72512fc8c7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_18 : T2 0x6cd5826148c85e ∧ T2 0x199580cd5826148c85e :=
  ⟨ck 15 0x2727462ae9c58f247a3594ac3c63c8e5f2457932716c66328f9e53470e71a394e4c6f283e3c57c2ce8b0e370d3a4378ccbf23a59562733865ce4b25b2a670d9859dc3c66978c1c3e3c364f0d87f, ck 16 0x1465b2c564dc6cac92ce4e4bc958e328f61723b8b19cca725997919c99f29873391a338d782e7165595e3471f264b1b94acab9394caca59c965945b38ce4f872b2724f1965e2cca718772f196392ce526e34b27259e2cc9970e3b1a59f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_19 : T2 0x119580cd5826148c85e ∧ T2 0x1b2980cd5826148c85e :=
  ⟨ck 17 0x98cb72954ab659351a4fca54964dc9e51723f19a392b271e319726f0cc3e49c53e34a79138a7c664b618dcc37f0e45e4c718af8acb1665653c2b8cd9e2728e36781e791b2721cb8f153c634b91be264bb31a558f09cce371a361cfca6874ce19e1d2674633e4699c54e496f1a53598d1b3c38f86c962b4f19594bc3a8f87439930f1bc36c9a09e71e95c8e31ca4ee31c719e72a4ccb8ccf0ab63386b18cdc4f858f23b197f, ck 20 0x2d261a37ca2dca394b633c8b8d0ee46b1985e4a67f28c63e329d8d49a8e5c98cb2e546873e1727791cc8ecb28e31771991df28ba90e974c785c3c9cc633e4ae2c6b265e4d0e731594d8dc9259cae54b721ce4b4e1b178de46c9c6692f2a70e64e46e2de1a64f1a962734e70c9e364d16e37147b28764ccba52f8d32c34f19c58c3c4ccf9c2cc38cde4973c8e468dc6336727ca8b4b872ae1b195ce51b3f2319e1c791e31a6578c8f28ce5e519c8d9557262787792c665ca38793c8d6390d9f8cd25c6658d27c8d8b63ca8d8b4a7c4e652b89c69cbe318e64d1d984e4d7c58ad18e1f919f2a95591ce51b0f38d2729595bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_20 : T2 0x35d32980cd5826148c85e ∧ T2 0x25d32980cd5826148c85e :=
  ⟨ck 19 0x51b649f29495cb951ca5f1991e4727943a4f9532f23992cd2a66378a38f18dbc1e33278d4c9b29e41bc9530e9c8bba49c5be15c5d165c68de328d62ae35c6959c5594ee0acaf32c69563531bc656659a5f28768d92b287b61b38d1c698d94dc68b719592b2f9519a52f298cb3c96359ca479957c598ccc79349ce4d296ca5718be46a72ac592d2be4a2f18d38c71e71e1d22b1b1e33e4b22e62dc1d87e5471a8d98d85c9cf1a54ae36f, ck 19 0x453c8af1299c6e4e72a5994b2c5bc6651b0ee3165e446e5e46f23664c6716c9c69595e19e334398d2f2696358f16386f94c71c5b256639ce1cc6598b4e53ca5952ad29378d29f2a6873c38e527954b197949de0f2ca8d68c3e4c5f24762b719990d99ce6538cf195a1e326c3ae31b2cf8d2b07a31e2b3c64e34b91c3e3478c72b91ca6c37c64e53961d2564cf1e331d077872dc3a1b66394ca9d946e4ab64b1ca7c92c9363ca78b27264d6e35897293c371f8d493c1e91dca9630f2bc659325e43c1cf16558be4c598d3c994b4e5f2962b32e0f0ecae4c69c99cc65f1964c719e5274cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_21 : T2 0x69e5826148c85e ∧ T2 0xd249e5826148c85e :=
  ⟨ck 19 0xd1a519cb3c3a469f0e8938e37269c69e0b6571b0b1dc654f8b41fc8e23971ae2ca6572c364d4e8cf1a2f25e4c95c3b165995794b1b1a8d86dc6ca69b0acb33654ec85a733911d9d8de1a6732a549bb1b1965992e1b51a393b0e794cf26389d8b2cdf163236d649c1b631be3467268f2a67c4727949c59c3e2656874772515ee4638bca8cdb950d2dc3a4694ff, ck 17 0x11c69c6693946d319f28ce3591ce352a729785a1f499acbc38d0de343a2c71ee530b38cc797c8ab9986c4f1e3533253ccac3982d9b94c667e47291c78f1964cccf2392e724d2c5b1e58c7c2e1e4e6347943a37e47348d665c64fc8ac70dc795258b6e18f4b26591f92d06dc87971a8378db85b1c9ac26caf8c72b199b138747c30db58d94b30dbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q2_22 : T2 0x1bb1249e5826148c85e ∧ T2 0x37c3b1249e5826148c85e :=
  ⟨ck 16 0x31b2714f1a54c67929e3319c79272391dc57934364afc9991ca786e1ca62e615cf0b9963465d83cfc69436ca95e29c713ac6a36c636352f8d2991e1e4f1a29ccb389719b1e2cb3c3946e47f2392d25a6571b0ce43f89d0f8c62eca96570d95e31b195b0f25386792f2987e2a58b645bc94d98b70d65f, ck 17 0x5ca728d8668cccb9cb94d4477c8d22cf2b92b31693719b263b21f16364e3594b19f8370b3b11e55e5c6a6332e4b2b264b3e28e73952a9cb9238cbc666ca3590e3c9b38a5b09ecae43b45bc368d1e4d91b2c7c68d91e71278d3951a7f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2_46 : T2 0x27c3b1249e5826148c85e :=
  ck 18 0x249e62b4793c66725c2d95a28e1f58d5ca1cb8d8b3c64e16d94c678cd918f8cc6c672b318f0d38dc98e70b31d8f94cc6cae2ccb3233a2f0cb871d8a59c32ee326c719794b27c5391e632e162f2ac6789c5c47931699f8b29e4fc627478c7872a794cb1b833634f3946cb2719a51e33e34b28acb9634adb06cb971a93927169e3364d79332667268b54f249ce92cb8f0e8cc6e593c564b87696715a92acd83d91acf8a95cc5b259a516e2e561b52d1e351d465338dc8e3c9995abc59a647663496cb8c95f299662b8d2e549ac8ee2ccb326f2654ce31c79927329bf

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed2 : ClosedState 218 (red2, blue2) :=
(br 94 (br 54 (br 98 q2_0.1 (br 114 q2_0.2 (br 42 q2_1.1 q2_1.2))) (br 42 (br 59 (br 96 q2_2.1 (br 136 q2_2.2 q2_3.1)) (br 63 q2_3.2 (br 67 q2_4.1 (br 65 q2_4.2 q2_5.1)))) (br 46 (br 114 q2_5.2 (br 74 q2_6.1 (br 82 q2_6.2 q2_7.1))) (br 52 q2_7.2 (br 48 q2_8.1 q2_8.2))))) (br 100 (br 50 (br 63 q2_9.1 (br 57 q2_9.2 (br 59 q2_10.1 (br 67 q2_10.2 q2_11.1)))) (br 54 (br 98 q2_11.2 (br 42 q2_12.1 q2_12.2)) (br 46 q2_13.1 (br 42 q2_13.2 q2_14.1)))) (br 82 (br 98 q2_14.2 (br 93 q2_15.1 (br 99 q2_15.2 (br 102 q2_16.1 q2_16.2)))) (br 76 (br 50 q2_17.1 q2_17.2) (br 88 (br 102 q2_18.1 (br 96 (br 50 q2_18.2 q2_19.1) (br 101 q2_19.2 (br 93 q2_20.1 q2_20.2)))) (br 79 q2_21.1 (br 73 q2_21.2 (br 118 q2_22.1 (br 124 q2_22.2 s2_46)))))))))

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

private abbrev T3 (z : Nat) := C (follow 10 (red3, blue3) z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_0 : T3 0xc9a8736 ∧ T3 0x89a8736 :=
  ⟨ck 17 0x3156c1ea3d21e46bc8e56331b98cc6c3c97198cb3939c3a5ec4c6731958dc5e323c3ac9ca99792cc98adc9dc598b38738c4ec939e4c6719e70e265c58cde1b628d8b672a33e3267187e2dca6a2c7954e2c9b938a73463f, ck 18 0x47138dc4e594758c66f21e1e53158ce78b1964e3346c64f8dca6563722d638cf8671a7199328fc8b985b1af1362b626a3c99e196dc932e2f934a70d9c4e4b99496b2af1a6386b70d1b8ace1cb92bf112bb9347193e1717898e4db0e63c5654f14e189dc36e3e19cb28bc678cb1e271c6721e371b3c999399624e715c9e4c1eb1a6563719d947168bb258e93519f2664dcaa52cbb28e4b94ace58d51bc98d85d8ad1b9859c69cf92c6b26362d8ce32f2554e14d9c59f2595653b1699872e25a719d8b2c64bcbe530c7662d372cae471b1ac72687473c39272e4ccf258e2e55f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_1 : T3 0x1b34f48736 ∧ T3 0x1334f48736 :=
  ⟨ck 15 0xd34aca4d1f18ce1f0eb29961e346e4670d790ba7588f1cf268cb0ec78cae5498ecae4c72363671a565ca7c4678b631b25b85b7, ck 22 0x49c5a9b19c9933c69651a73993c34da33c9969ca559593932c6671a45d71ac99653b93352e531a339c938de4d299937326c39b25aa563339352e4cb8c569f264cc6d9726a32b29e2d1b9379549664771a8d2e3729e50ed0ce33c47b0b987f2a54acae2a56794c98b959e2b172749b8c3659c8dca8f2f28d94ce33269723978b1ac6e4ca665c716632f08ee52ce2de25cb4b1368b47c4e591b64accca9e5272acca5f286ce5938cd718ccb9595c398ce3536352b91b3e35198ccf163534f1a959565762c6749953b30cb39671173a37c21e6e41ee5538c31dc89f1e2b2e3234af2a667178ad1a373266d9516c6586d1bc66c633a3951acf298df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_2 : T3 0x37a9f8f48736 ∧ T3 0x6e47a9f8f48736 :=
  ⟨ck 16 0xcb1c98e2f14e8e3662c69cc791f25586d0de2cae30f94719f0e2ce52c5b85cb915f0c7947839b1f16a1e2e339531b2f, ck 19 0xc73322d2c9b9272ce2d271f2631ca792cb4c5a3638e30e973397299714e7159e2cc772919e47328b3f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_3 : T3 0x4e47a9f8f48736 ∧ T3 0x3451f8f48736 :=
  ⟨ck 19 0x6d270e5634a5c636cf265672538c719d296e33637261c72ce2cf18d939530f39299cae31758c6731a965473c8d69e15d1e34654b971a8dcaf2478671e5172e34a71b1a792732b364d394724e71719347a37193b24c6e654d8cf2998c6717879719a965671391ca791b8f8c64f30e58d1f258ce4f24fc19e4e34e19b0b6346cde46a795263c59ca39ca362e2b5836e4bca6599323978cc7e5330d935b2c6398cab62d1e3585b31f251ae62f193f03e3945a94cbc38c71e31a77096d997923d269593c8e719523e4d84cf165e3e317191d395874ce94f8ccacb28ccf9555193c694bc359f, ck 19 0x2ca635c689cb965ca35a4c6cf1a91e1b9372a960ee23ce326a567951716e2cca4dc98da2e395c93b9463cacb234e5b078d8dc99598cb2e4d4c53b2a76471df2564792b8b264e47c663c98e4be349c66370e52e2e2cfc43e934b3871c9e50f9549b4b1715c0fb86b1a71716567c9949ba4d9499c99cc9cb13693e50d8f2b239972c683c7f16998cccb9391b49b166c8b728e87652b367169b9515a347958dc639e4744ce27c68d9d6319c8d9ca3a8cf194b94e58d79169c5b2a70e339c8d87c998cf2e264dc1cf2598dca5565558fc394e51b2a55c79339315e459371b0e792c7194f1a1e65876471b8f22dca63387f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_4 : T3 0x2451f8f48736 ∧ T3 0x1a2cf66436 :=
  ⟨ck 20 0x2b2659c71c3a5c94c665e599589c1f48d8cf3c4b4965ce4b9616a2b36c8d7238f86c365f24e345b934c966e54c386de54c95a4f197c69163ca3970e79349e53c9950d95e633837c4e329738ce2ce1737260dc4f8d4cca633392f8d235c6c72c5a1b26e4ccae46f83c71a3e296352e67270d589caf0d9933878f94c63c6635c5a53c1bb8cc719a71cc633a334b5630ec97c1b2e4c3a63726e4f239933394b2ccb872b39526a738b44dca6c9e333219db8b34f23638d499c8d789b1b29949cf934661cf24e98cdcf2961d2e4cb1d19cae4d8d8c5c6df, ck 15 0x6c616e4a767170e338e4d59546c794ab26e53949c6ac64bf0e63331ae558f199394ccc731b8c969e2cc6dc664c6e86d4ae4ca5cab7⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_5 : T3 0x33122cf66436 ∧ T3 0x6443122cf66436 :=
  ⟨ck 17 0x34aaccb2a94e3c62d547711a4f16729c598a7939f1a58d638b8d272b326364e79547198df263938d2739332cb1ae34d199709f29c658b58cf16a3f23a4cb3265659c9c593726398d39718b9e2b130ef273866571996738d2cb2596725a1bf, ck 18 0x83db1acb238bc59954e31ae3c96329b8d2478e67899ca9c366562bf1664c5c637874b30cec68d6ca65b8d0f1ca9995ca39594e3c6f18cb65923d8dc66a8ae532654cf1c6965e4ca68f19c9f21e6634b95931c671956b858acc772993365e34b25b18e71a366532ce4e78cce1c6f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_6 : T3 0xcec443122cf66436 ∧ T3 0x8ec443122cf66436 :=
  ⟨ck 19 0x11b4a370e53c65a62e34b1cabca3396594cc2db29c5b24ace3978b9532b4c9762ccc6aa2f2972a564fc8da586d91c2f3278d21cce7268dc9b8cacb1a4dc8e33958bc692e726566e32cc99b19f19631cca6d0f8b2c3a2dc95ca96679342f1c69952de346cb2c9f18ce19c78b1c5b139b934b2b2b29969f, ck 20 0x1512adc4772a58b4ab65c34d3627b155358ae4da2d94ab296cb87c6593332364e2d79498f0dc8f94a9cac6c67268b5e54a874f26c6cae4aa71b1b8d325639c99ca539926cab8cc93b9931731a3dc8e529e63333586d47c54e595273466f2a968ce357269662cafca4ccb8c96e4726538f2537923c67930f32b0e2ce43d26e372993b29c8e62e78ccc5ca726638f23398ce330e6729d38b29c3f18e6478cf26661b626cf278ad298d5951e29e57158d594d632f26c26a726e3b94aca363c61e329d8adc995f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_7 : T3 0x37aa08f66436 ∧ T3 0x6a47aa08f66436 :=
  ⟨ck 17 0x11661ec4657a54a1e49fcaa2e1d947a0b86f178574c9c95c4aef0e470ccbe1a38c67cf163918cdc7295e32c67c5a519c78e5326c6372a578ca3709e72688fe0e8b2b9ca58d8d32aa3738d9c4e1f874f, ck 13 0x8f251f49985dc5a391e1b17972639338ccb48e384dfc2e62e0e35f287278c5b16cc663f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_8 : T3 0xe10a47aa08f66436 ∧ T3 0x19a210a47aa08f66436 :=
  ⟨ck 14 0x34a92dc651e5c64ea526f1598e5278e2d4ca33e16533f079272c9f0e68c9b89f, ck 15 0x94ae51e3c9ab239a364b954e2c6f161ba3659c8d90dcad8571c9cc4acf946716565f2396513b2719cb8c8f1a338f2a3f294671e61c9a72aa794ad2792d078e1df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_9 : T3 0x38e1a210a47aa08f66436 ∧ T3 0x6408e1a210a47aa08f66436 :=
  ⟨ck 17 0x11c6b0ec86da4f26399332cc68b32e479171caf2ca598cfc94cb2c6c64be34a719718f233c36e13732ca6332fc2e31e61b28f11d91b2de2a72971acae3168b2cb95e4d434b8d98cd3c3bc3a34d25c564e591cf9325c8d4bc38ec649e63e1ca94f159a5c63e4d2a36935c5a723f, ck 17 0xd8f0ec7199721e722e38732e319c9ca98739565c594df0e47951a8f2c5e35646c9b2999e332cbc2ba959961719b2b265726719653e54b18ce35e27272711e395e19c347cb294ce0ebca9ca35473f128db99249e36c78b42f2a33e2ab294ace3952f168dc64da539e0ed2c5b0d8b58d62c77166954e169cce553c81f18f38df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_10 : T3 0x4408e1a210a47aa08f66436 ∧ T3 0x67343208f66436 :=
  ⟨ck 17 0x3523c638dc4e6651b2b29b1aac6f25646794e531d38b26f15a1d8d90f51b1b22e66725c98b399f19878acb25725d8785cf18e368e1c73295964a7636546f926c65c1e5646e5c664de2c7195c1d9cb2958f266a52ce52c73ca669c651c9e363653e53319c399ca71a3c59c9265c65e31b25b60f2637e1671acc66718adb29968e16d1c9ac6b72a56663329ce172c99e4d2f1338b394ce274a72b266a36556795f, ck 19 0x552a4bca4e26e467c3981d963724e7178a97170e372363e2cf29923cc9cec8e58ce5519b8ce54a59731a72873e4d312e8d235f149d9ca96392b2eb06726b99dc2c67a4cccb38a3cac9b8d32564dc3a53933ca69b1657947372929d0e358f19e3543cb94c9e28d39327c2e966c8df⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_11 : T3 0xcd07343208f66436 ∧ T3 0x8d07343208f66436 :=
  ⟨ck 12 0x4c595cb293c96526632f2357c98e3478719c794b298f273ca916e54d4e37, ck 19 0x1a70d394b722ba59664a7265f09a5519b96f25946c3e5395194bc78d869931ae4dcf0e6962c9b2a5b8c71d0e3e2b5298f5915c572a5bc654b65458acb63e18f2938e52ac7619c6cb29be3532b94b22cd8e5294f8cac549d658c6f13b95e47158f0e472a67c663636625ce34ca38df1a3998e49771564b272e54b8d31c9c64eb29f23318cfa4cc355b3167297f25a5934e4cca719ca32f8d2d2c672a59532b2e5ca3665c3c663e54ccb2c69a91dc958652e79317c653a4f8c8dcc9729172e5362ccf2637949cb4b29562d4e4ec99a27271e564bca992595b24b726c9658de49f191ca333956e2b1e4d935319cbf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_12 : T3 0xce68a43208f66436 ∧ T3 0x19b8e68a43208f66436 :=
  ⟨ck 21 0x1ca65a338d62f0e538e47894a56cacb9652cf2a78cd46b26cc66546f0e2f93469c4e931bb1670eb2638b7c51393c67938e2a4ce459c3733c4cd3e32c8dcaa39e5238cb979315cab295c6564e83bc5f29a94d6349718d4be52a3716caa8b8f8d19e1a726f25694ce34b3951c6d1c98f92d384e5c72f, ck 18 0x3163c589b398f1a56652b38d9c563663ca59351ae365398acb2f1a6919570db98cb316ca5e25d12ce36333ca5b245adc2ef21e2d6351e4a5acc65e474597465e31bc9661cb64668cbc9c5b2379349678cb1a4e5c4b39539e4cc999c685767c49e48f0dc6b94ca638fca472e54b194d8cf268db931371c63c94e71665e326c70f24b963cb9263b25a4d64f299371a32f0d9595c92e952bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_13 : T3 0x11b8e68a43208f66436 ∧ T3 0xd1c8a43208f66436 :=
  ⟨ck 18 0x2f29b2a705e588f25e3538d4697935394c9c6651da532f25e532a971b28b2f24b3f164cb1e29e34f290f49b62c39e32ca537c5a4cccb962ccca72ac794791b455e52a5718d9e3299724f0de4c363271b9c367264a6e4e3c9596567ca94ab3925694d673925c732e50ab671a39cb89a9cb238e4af2978b26972b2a3f, ck 18 0x53066e394a96d926729c7971a4da4ace532e33c69a1b99993c61b1e2cb2c787514ea792ac96716c3f266635164b722d9ca6c3c68b991d8d19cac672e31f12e58762b3e2c96ca786a6c68e27c1ad9c58dc59a51cc39e2a3c56ce356331cb92716ce4cde54c5a718ad9c98c6d9993524dc99dc6a593389e4f155938cb26f234d2e51678999de544e59c70e389638bf253a25e31d938cd9553721bc5a5652d299e558b4b1566cb19958de2b1b271794bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_14 : T3 0x91c8a43208f66436 ∧ T3 0x1a0cb86436 :=
  ⟨ck 18 0x2a8f0f2368c7650e5ca7ca34ce34715b299e17394acac726a78c4f4e330d99e3553c9a5655594e4b25b94ac9b2b9178cc6cae52cc6cae2c36665749cac5999f258d91ccae3330e94e6946e716652b31e1ce652cb4ad3e1b0d3e523bca991a7385972ccce54ce552cb3265358b6f, ck 19 0x31ca64cbc987a5875cb0e564785cb62b1cf264a78372338acc67c3664a7e4d3196331787e32a3658b3ca1679ca8bf2661a371b138739e2d1a7268d92c6bc9a58ccc39f23946e4cf930e939351e467c393e4d523916d933c98e0de34bc6bc58b592d2978d298d99723a87e33531acb2c8e6b095e9b253a79244fc5716639972e555329a32f1bc5932d8ccac59c933c8b9478572bc4f897296338d936315f1b29998367e3461dd1989b1d8f231ec1b8af931c68e7263cc592f8c658f0eca632ce4dca72635c62df0c6d8ab8c72c52bb94ca9c69c9e31c60e5cce618ef85c8e1de4a8caf18d87617724ab98f90eb318ec5964e2e8d8d473f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_15 : T3 0x34320cb86436 ∧ T3 0xd1e7e4320cb86436 :=
  ⟨ck 17 0x2b25ca93592d61b95549ab932ccaac78b266363c9f23687694b32ce2d2c678c6cc68dc6586ef266387637138aae56650ec4e36539e52b2a54e51bca3cb94d1b1b2e49c8e718726e3259e2b8d2af1a2ad8cf8ad453994e2b371a372ca2794e7c363653318ee55466391a5c66f1a2bc638e31b8de15c4c379ca572559d893a694cf18f296671a58c7e31b1b3258c72e469cb6c317178c8dcb265e4ccc9f2f, ck 19 0xb50c1e5acb386d46e4ab463c5bc8ce2b8972e8cd934e5ca91b29e2c68f22c799795197258de33331a71a972a46fc6529e1c659c5e29cbca839b26732665c9e2d4a9e139c659f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_16 : T3 0x91e7e4320cb86436 ∧ T3 0xd147e4320cb86436 :=
  ⟨ck 21 0x516997265c3a3929d93165c678a62e35953c98b65c878e8de32a6c6c96722d8d3ca92b8dc58d3b1a39e49ca56364cf7196634e6333564728e57c6694e2e32571e3619ca5ae53c654d8d1d3954a37930f1665963a7147671986ce646c5fc396589ca78d8cc64f92ce4c39c78cc56e4ca6c6b85b4c8f291d2acca36ec8e394f299347c665648ec4dcb8c9cf922dc8d9b1aa4bc89ca7b29a2f94c6666371999c6964cdcb19a7c639386d2ab23e59295c69c53a1b2ec98da4f1877953332a3672ce3527237195b1ab29647671a965c8e4e35933f, ck 18 0x4b163c6b24e4e70e62b27293bc569632c3b1b8c73c64e4d4c6e31b29c9e477162e98ca27c9b29638ac6f1966933c66363c6363594d4ae1d1be1cca2dc672a34b955c566347e331b16536713c671a5c65626ca3e5469c339e32f2a54cca9b1e9e45cc694bb18e958d2b297ca17c9959e4694e7318e3ca998b31cacb94ca5cae4ef18c6b1b9658c51f82dcc791c4796474b931ae53ca67859c62e8d89e72963e4c5b18dc99a1d83e63638f269658dc6663e31692f21e47594c6f1c4d9f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_17 : T3 0x9147e4320cb86436 ∧ T3 0x67f269a0b86436 :=
  ⟨ck 17 0x4b49a9674ab19a5346378b721ca7067b8ab8cb2f2958d32e314cb87caa5297e1ab372906f232f8d2e46e2ca3664b30edca95372966963529dc31786d9871b3e2cca2fc4b2e2d3943938cf2338af394b2e2c1be329c3c3c568cee4d3321b495e64d453926f19bc34e2da4ac71d195a6f1a61e1b8cbc64738d325bc6947267169c99e2b319cc6e1c73907c7f, ck 20 0x349ca964f199652f26312eb26b19719e4c635c718f0e71e519674e526cb2b19718fc6a62ce4c3591b706f8c9d29d1b94d1adca4ea59328f32986e628d39d3e28b647c63395c93e469c3953c8bf18e5a552e5719a383c6785c99f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_18 : T3 0x47f269a0b86436 ∧ T3 0x69c269a0b86436 :=
  ⟨ck 17 0x51c63c1d65c6539c6323e29715cc995e1c4f1c66561b7299678b1ccb23994e32f26658e52e4d32e46f26531bca9394df264d86ce0f54792ce4cb24d946c8d38f9c96e446f1a996c347b265f25998e54b265c3e4e541f88f1698ec52e2c59e525770e1ce2de1a635c62ce53c4b92cf94af16615c6ae31b95195ca65a632f299539e4cac3c589b658cb62d3cb8c59d2b0e572653663c368b62ce1b1c697b2646b8d68cd27e264ec99c666c3652e64ccf246d3f, ck 15 0x45b1719c681ef218f65c8e92e2a6e4b8c772a98ccb9178b32638b45f88da33ca8d8be18cec561b59c9f1a699167662a3e32c36c6358d1f11d8dc8fc38d51e528f1c69e31d531b131e3992f1b9546c68ca71b8c73c8a63f0e6a94b1719719bf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_19 : T3 0xd489c269a0b86436 ∧ T3 0x9489c269a0b86436 :=
  ⟨ck 19 0x316c5d18f14e3c91b9871d87c0f4ae59394b8cc3c3ca37c958cb1e139c6c7264e7950f32a19cbe52f0e98b65479269731657c8e646e91c9ccf236319a34f89c2acf91b718e9933875139b3079b152663e94a6f85d1cb183d7264cbb872a72c9999c4d937261e8bc561b38c63a6e4e175ca64de32ca72cca8e591fc31ac3b2e317299c83cd137a553e0f518ad9651bc37278952e347c6684f721f2695f, ck 21 0x331a872b9c992bc6654e2cf154c9e34ab94f1a29e1cc63e3588cec5b2597c3273949c3b8732ac3a35f232d8c5639c69720fa3c64c9e1f8c39998f28d51c3dc6658c7391b271f29989e631c5a5f8ca719cc68d3a53726953e18979c9a65726c6562b4ec9393c66362d1b64c7934b2e52c9c99ca67167919746927718e4e43c5c3e4bf154b1794725947ca73f22cba51731b18f39624cf2e53119cf18b338caf117b2993139ec8ae1947cb8d1ec6c4e1d178e166cf9531a70b1e4e1c72ab94f191b68cb1aaf21cb964cce30eb29c556f2361d962a55cc3c65ca4ecb8c99d919c6c5c9ca3963b8cf2934ae55873b2318f2e53329c97952c3a2caf635f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_20 : T3 0x3261a0b86436 ∧ T3 0xc6aa4261a0b86436 :=
  ⟨ck 17 0x71a39c70e38c71b1b8b19f28b654b64cd89b2f0b29b1a3e632878f18dce1654e5c6f0e4a2f94e1b3c358cae172c6b2c658e5e31c7168f1a37c391e1963c572aa78c52e391f14e92cbe2b5329aa5ca6c333e51c5361fc8da324b95e546cae2e1cb25b6349659331e2d27c837a3371992679552be548dca347965ca5933949f8b3189ef158e61791d8d1e259e4670ce3729378c7293705d8d9529f1960e723572c7e19b1599c6598d938b4cbc9a38d1e4d17c6598d18f8cc6c6e46d950e70f16f1654b9931b236a378d4cf8c671c9a730e4dc63929d89df, ck 19 0x4c6b2a3c64f1999647199ca9f249a6798d64cb2e531b2e4c672e3334339790b95c8e70a6e1738c6f1965c967952b258e2d2b1af262f1a8ad8ad94fc6939497299e2cb9351cd95298e37265978cb319c69e32b1d8c63c6e474667259f1363289caf0e794b46c99c4e94b794c732b8d4b2b24e5c58e59f⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem q3_21 : T3 0x86aa4261a0b86436 ∧ T3 0x4a4261a0b86436 :=
  ⟨ck 17 0x23a4f26c598e5316c95e2c9c1f1a57c568e543c9e1a4f88fc8758cb8b2a6e35349b394b0f19a4e33e4d2c9631ccf2aca62b7159363f231e31d8a6cb14af1e32c8f8ca5984573e1f19474aa79357299287ca69795459cc33b9531a7267f0d91e1c38dc1e4f2546e26e39199f93193731a8aec69349ce362be27254ce1bc64761ca39b8cbc8e591b256c9a792ce07c46b67f, ck 19 0x22cf23c8b18f72a31e3394d29f187961e58d4b926c395b23f113cb899ce319c98ce5e52c3316ec8e68e61e535f1362b938c6e54a2b718de48d8ce333c994d93ca6872c67867138de4be0dccc5653c6646cae615b64d9499671e1c7e4c713316791f0da33928bdc4d1c92d64f38b327c692ce90bc738c6b651ac6c3a7196531b8ab2e4de1ca9b2a5c5fc964cc721de30f518da8f2b8c371c6661de549d286f21b89dc29ba3e4c6e32a57521cde272954b47ca367138e4b51aa33c1e370bf1a9364b3946d1ce4392b7298d65c94729f0d664f2f0ad0ee54e4d89caca7872a3e592ac98f23caf2a9932a4f8b4bb91b2972a5718dc61e270e7c8b867c98caef⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem closed3 : ClosedState 218 (red3, blue3) :=
(br 54 (br 67 (br 38 q3_0.1 q3_0.2) (br 61 (br 102 q3_1.1 q3_1.2) (br 63 (br 122 q3_2.1 (br 114 q3_2.2 q3_3.1)) (br 69 q3_3.2 q3_4.1)))) (br 50 (br 61 (br 69 q3_4.2 (br 49 q3_5.1 (br 34 q3_5.2 (br 59 q3_6.1 q3_6.2)))) (br 65 (br 122 q3_7.1 (br 82 q3_7.2 (br 132 q3_8.1 (br 52 q3_8.2 (br 142 q3_9.1 (br 32 q3_9.2 q3_10.1)))))) (br 67 (br 57 q3_10.2 (br 52 q3_11.1 q3_11.2)) (br 69 (br 57 q3_12.1 (br 55 q3_12.2 q3_13.1)) (br 71 q3_13.2 q3_14.1))))) (br 46 (br 65 q3_14.2 (br 67 q3_15.1 (br 63 (br 71 q3_15.2 q3_16.1) (br 69 q3_16.2 q3_17.1)))) (br 52 (br 38 (br 63 q3_17.2 q3_18.1) (br 78 q3_18.2 (br 82 q3_19.1 q3_19.2))) (br 38 q3_20.1 (br 82 (br 26 q3_20.2 q3_21.1) q3_21.2))))))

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
