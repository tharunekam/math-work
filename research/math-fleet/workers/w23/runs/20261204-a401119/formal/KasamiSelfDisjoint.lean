import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FourDigits
import FleetResearch.W23.A401119.FourPeriod
import Mathlib

namespace MathFleet.W23.A401119

def kasamiPositiveDigits {m : ℕ} (a b : ZMod m) : List (ZMod m) :=
  [0, 2 * a, 2 * b, 2 * a + 2 * b, a + b]

def kasamiNegativeDigits {m : ℕ} (a b h : ZMod m) : List (ZMod m) :=
  [a, a + 2 * b, b, 2 * a + b, h]

theorem kasami_five_histogram_lt {x y z w : ℕ} (hxy : x ≠ y) (hzw : z ≠ w) (h i : ℕ) :
    fourDigitHistogram [x, y, z, w, h] i < 4 := by
  simp only [fourDigitHistogram]
  split_ifs <;> omega

theorem kasami_histogram_pos_iff (xs : List ℕ) (i : ℕ) :
    0 < fourDigitHistogram xs i ↔ i ∈ xs := by
  induction xs with
  | nil => simp [fourDigitHistogram]
  | cons a xs ih =>
    by_cases h : i = a
    · subst a
      simp [fourDigitHistogram]
    · simp [fourDigitHistogram, h, ih]

theorem kasami_double_relation_impossible {m : ℕ} (a b : ZMod m)
    (ha : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * a ≠ 0)
    (hbad : 2 * a + b = 0)
    (hmem : 2 * a = a ∨ 2 * a = b ∨ 2 * a = 2 * a + b ∨
      2 * a = a + 2 * b ∨ 2 * a = a + b) : False := by
  rcases hmem with h | h | h | h | h
  · apply ha 1 (by decide) (by decide)
    linear_combination h
  · apply ha 4 (by decide) (by decide)
    linear_combination h + hbad
  · apply ha 2 (by decide) (by decide)
    linear_combination h + hbad
  · apply ha 5 (by decide) (by decide)
    linear_combination h + 2 * hbad
  · apply ha 3 (by decide) (by decide)
    linear_combination h + hbad

theorem kasami_digit_support_impossible {m : ℕ} (a b h : ZMod m)
    (ha : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * a ≠ 0)
    (hb : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * b ≠ 0)
    (hs : ∀ i ∈ kasamiPositiveDigits a b, i ∈ kasamiNegativeDigits a b h) : False := by
  have ha0 : a ≠ 0 := by simpa only [Nat.cast_one, one_mul] using ha 1 (by decide) (by decide)
  have hb0 : b ≠ 0 := by simpa only [Nat.cast_one, one_mul] using hb 1 (by decide) (by decide)
  have hh : a + b = h := by
    have hmem := hs (a + b) (by simp [kasamiPositiveDigits])
    simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with he | he | he | he | he
    · exact (hb0 (by linear_combination he)).elim
    · exact (hb0 (by linear_combination -he)).elim
    · exact (ha0 (by linear_combination he)).elim
    · exact (ha0 (by linear_combination -he)).elim
    · exact he
  have hzero := hs 0 (by simp [kasamiPositiveDigits])
  simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false, ← hh] at hzero
  have hsum : a + b ≠ 0 := by
    intro hz
    have ht := hs (2 * a) (by simp [kasamiPositiveDigits])
    simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false, ← hh] at ht
    rcases ht with he | he | he | he | he
    · exact ha0 (by linear_combination he)
    · apply ha 3 (by decide) (by decide)
      linear_combination he + 2 * hz
    · apply ha 3 (by decide) (by decide)
      linear_combination he + hz
    · exact hb0 (by linear_combination -he)
    · apply ha 2 (by decide) (by decide)
      linear_combination he + hz
  rcases hzero with h0 | h0 | h0 | h0 | h0
  · exact ha0 h0.symm
  · apply kasami_double_relation_impossible b a hb (by linear_combination -h0)
    have ht := hs (2 * b) (by simp [kasamiPositiveDigits])
    simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false, ← hh] at ht
    rcases ht with he | he | he | he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl (by linear_combination he)))
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination he))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination he))))
  · exact hb0 h0.symm
  · apply kasami_double_relation_impossible a b ha h0.symm
    have ht := hs (2 * a) (by simp [kasamiPositiveDigits])
    simp only [kasamiNegativeDigits, List.mem_cons, List.not_mem_nil, or_false, ← hh] at ht
    tauto
  · exact hsum h0.symm

theorem kasami_digit_modsum_impossible {m : ℕ} [NeZero m] (hm : 7 ≤ m) (a b h : ZMod m)
    (ha : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * a ≠ 0)
    (hb : ∀ j : ℕ, 0 < j → j ≤ 5 → (j : ZMod m) * b ≠ 0)
    (he : Nat.ModEq (4 ^ m - 1)
      (((kasamiPositiveDigits a b).map ZMod.val).map (fun i => 4 ^ i)).sum
      (((kasamiNegativeDigits a b h).map ZMod.val).map (fun i => 4 ^ i)).sum) : False := by
  let xs := (kasamiPositiveDigits a b).map ZMod.val
  let ys := (kasamiNegativeDigits a b h).map ZMod.val
  have hbnd (l : List (ZMod m)) : ∀ i ∈ l.map ZMod.val, i < m := by
    intro i hi
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hi
    exact z.val_lt
  have h2a : (2 : ZMod m) * a ≠ 0 := ha 2 (by decide) (by decide)
  have h2b : (2 : ZMod m) * b ≠ 0 := hb 2 (by decide) (by decide)
  have hp : ∀ i < m, fourDigitHistogram xs i < 4 := by
    intro i _
    apply kasami_five_histogram_lt
    · intro hh
      exact h2a ((ZMod.val_injective m hh).symm)
    · intro hh
      have hx : 2 * b = 2 * a + 2 * b := ZMod.val_injective m hh
      exact h2a (by linear_combination -hx)
  have hq : ∀ i < m, fourDigitHistogram ys i < 4 := by
    intro i _
    apply kasami_five_histogram_lt
    · intro hh
      have hx : a = a + 2 * b := ZMod.val_injective m hh
      exact h2b (by linear_combination -hx)
    · intro hh
      have hx : b = 2 * a + b := ZMod.val_injective m hh
      exact h2a (by linear_combination -hx)
  have hlen : 5 < 3 * m := by omega
  have eqh := four_power_multiset_rigidity xs ys (hbnd _) (hbnd _) hp hq hlen hlen he
  apply kasami_digit_support_impossible a b h ha hb
  intro i hi
  have hip : 0 < fourDigitHistogram xs i.val :=
    (kasami_histogram_pos_iff xs i.val).mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [eqh i.val i.val_lt] at hip
  obtain ⟨j, hj, heq⟩ := List.mem_map.mp ((kasami_histogram_pos_iff ys i.val).mp hip)
  exact (ZMod.val_injective m heq) ▸ hj

theorem kasami_product_not_four_power {m a b : ℕ} (hm : 7 ≤ m)
    (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) (h : ℕ) :
    ¬ Nat.ModEq (4 ^ m - 1)
      ((4 ^ (2 * a) - 4 ^ a + 1) * (4 ^ (2 * b) - 4 ^ b + 1)) (4 ^ h) := by
  let : NeZero m := ⟨by omega⟩
  intro he
  have hA (j : ℕ) (hj : 0 < j) (hle : j ≤ 5) : (j : ZMod m) * (a : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero ha hj (by omega)
  have hB (j : ℕ) (hj : 0 < j) (hle : j ≤ 5) : (j : ZMod m) * (b : ZMod m) ≠ 0 :=
    four_index_unit_small_ne_zero hb hj (by omega)
  apply kasami_digit_modsum_impossible hm (a : ZMod m) (b : ZMod m) (h : ZMod m) hA hB
  have hpos : kasamiPositiveDigits (a : ZMod m) (b : ZMod m) =
      ([0, 2 * a, 2 * b, 2 * a + 2 * b, a + b] : List ℕ).map
        (fun i => (i : ZMod m)) := by
    simp [kasamiPositiveDigits]
  have hneg : kasamiNegativeDigits (a : ZMod m) (b : ZMod m) (h : ZMod m) =
      ([a, a + 2 * b, b, 2 * a + b, h] : List ℕ).map
        (fun i => (i : ZMod m)) := by
    simp [kasamiNegativeDigits]
  rw [hpos, hneg]
  let v (j : ℕ) : ℕ := 4 ^ (j : ZMod m).val
  change Nat.ModEq (4 ^ m - 1)
    (v 0 + (v (2*a) + (v (2*b) + (v (2*a+2*b) + (v (a+b) + 0)))))
    (v a + (v (a+2*b) + (v b + (v (2*a+b) + (v h + 0)))))
  have hv (j : ℕ) : (v j : ZMod (4^m-1)) = 4^j := by
    simp only [v, ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat, four_power_cast_mod_index]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hle (t : ℕ) : (4 : ℕ)^t ≤ 4^(2*t) :=
    Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (hle a), Nat.cast_sub (hle b),
    Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
  simp only [Nat.cast_add, add_zero, hv, pow_zero, pow_add]
  linear_combination hcast

theorem kasami_product_not_two_power {m a b : ℕ} (hm : 7 ≤ m)
    (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) (t : ℕ) :
    ¬ Nat.ModEq (4 ^ m - 1)
      ((4 ^ (2 * a) - 4 ^ a + 1) * (4 ^ (2 * b) - 4 ^ b + 1)) (2 ^ t) := by
  intro he
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨j, hj⟩ := ht
    have hpow : (2 : ℕ)^t = 4^j := by
      calc
        (2 : ℕ)^t = (2^2)^j := by rw [show t = 2 * j by omega, pow_mul]
        _ = 4^j := rfl
    exact kasami_product_not_four_power hm ha hb j (hpow ▸ he)
  · obtain ⟨j, hj⟩ := ht
    have hle (r : ℕ) : (4 : ℕ)^r ≤ 4^(2*r) :=
      Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
    have h4 : (4 : ZMod 3) = 1 := by decide
    have hpos : 0 < (4 : ℕ)^m := pow_pos (by decide) _
    have hdiv : 3 ∣ 4^m - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [Nat.cast_sub (by omega : 1 ≤ 4^m), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, h4, one_pow, sub_self]
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr (he.of_dvd hdiv)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (hle a), Nat.cast_sub (hle b),
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h3
    have ht' : t = 2*j+1 := by omega
    rw [ht', pow_succ (2 : ZMod 3) (2*j), pow_mul (2 : ZMod 3) 2 j,
      show (2 : ZMod 3)^2 = 1 by decide, h4] at h3
    norm_num at h3
    exact (by decide : (1 : ZMod 3) ≠ 2) h3

end MathFleet.W23.A401119
