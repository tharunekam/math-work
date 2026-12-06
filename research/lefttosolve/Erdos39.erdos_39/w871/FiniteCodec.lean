import Mathlib

namespace Erdos39.FiniteCodec

/-- The integer tag of a label on a bounded dyadic horizon. -/
def signedLabel (j : ℕ) : ℤ := if j % 2 = 0 then (j : ℤ) else -(j : ℤ)

private theorem signedLabel_injective : Function.Injective signedLabel := by
  intro i j h
  unfold signedLabel at h
  split_ifs at h <;> omega

/-- At a change of the maximum label by one, the possible tag sums are disjoint. -/
private theorem next_label_ne (s m n : ℕ) (hm : m ≤ s + 1) (hn : n ≤ s) :
    signedLabel (s + 1) + signedLabel m ≠ signedLabel s + signedLabel n := by
  intro h
  by_cases he : m = s + 1
  · subst m
    unfold signedLabel at h
    split_ifs at h <;> omega
  · have hm' : m ≤ s := by omega
    unfold signedLabel at h
    split_ifs at h <;> omega

private theorem labels_of_nearby_maxima {r m s n : ℕ}
    (hm : m ≤ r) (hn : n ≤ s) (hrs : r ≤ s + 1) (hsr : s ≤ r + 1)
    (h : signedLabel r + signedLabel m = signedLabel s + signedLabel n) :
    r = s ∧ m = n := by
  rcases lt_trichotomy r s with hlt | he | hgt
  · have hs : s = r + 1 := by omega
    subst s
    exact False.elim (next_label_ne r n m hn hm h.symm)
  · subst s
    exact ⟨rfl, signedLabel_injective (add_left_cancel h)⟩
  · have hr : r = s + 1 := by omega
    subst r
    exact False.elim (next_label_ne s m n hm hn h)

/-- For J>0 the tags up to J occupy an interval of width 2J-1. -/
def offset (J : ℕ) : ℕ := if J % 2 = 0 then J - 1 else J

def width (J : ℕ) : ℕ := 4 * J - 1

def digit (J j : ℕ) : ℕ :=
  if j % 2 = 0 then offset J + j else offset J - j

private theorem cast_digit {J j : ℕ} (hj : j ≤ J) :
    ((digit J j : ℕ) : ℤ) = (offset J : ℤ) + signedLabel j := by
  unfold digit offset signedLabel
  split_ifs <;> omega

private theorem digit_bound {J j : ℕ} (hJ : 0 < J) (hj : j ≤ J) :
    digit J j ≤ 2 * J - 1 := by
  unfold digit offset
  split_ifs <;> omega

def pack (J j x : ℕ) : ℕ := width J * x + digit J j

def encode (J x : ℕ) : ℕ := pack J (Nat.log 2 x) x

private theorem high_digit {C x y a b : ℕ} (ha : a < C) (hb : b < C)
    (he : C * x + a = C * y + b) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have hh := Nat.mul_le_mul_left C (show x + 1 ≤ y by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_left C (show y + 1 ≤ x by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega

theorem pack_sum_parts {J i j k l a b u v : ℕ} (hJ : 0 < J)
    (hi : i ≤ J) (hj : j ≤ J) (hk : k ≤ J) (hl : l ≤ J)
    (he : pack J i a + pack J j b = pack J k u + pack J l v) :
    a + b = u + v ∧ signedLabel i + signedLabel j = signedLabel k + signedLabel l := by
  have di := digit_bound hJ hi
  have dj := digit_bound hJ hj
  have dk := digit_bound hJ hk
  have dl := digit_bound hJ hl
  have low₁ : digit J i + digit J j < width J := by unfold width; omega
  have low₂ : digit J k + digit J l < width J := by unfold width; omega
  have hp : width J * (a + b) + (digit J i + digit J j) =
      width J * (u + v) + (digit J k + digit J l) := by
    unfold pack at he
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hs := high_digit low₁ low₂ hp
  rw [hs] at hp
  have hdigits := Nat.add_left_cancel hp
  have hz := congrArg (fun n : ℕ => (n : ℤ)) hdigits
  simp only [Nat.cast_add, cast_digit hi, cast_digit hj, cast_digit hk, cast_digit hl] at hz
  exact ⟨hs, by omega⟩

def InBand (j x : ℕ) : Prop := 2 ^ j ≤ x ∧ x < 2 ^ (j + 1)

private theorem ordered_sum_bounds {r m a b : ℕ} (hm : m ≤ r)
    (ha : InBand r a) (hb : InBand m b) : 2 ^ r ≤ a + b ∧ a + b < 2 ^ (r + 2) := by
  obtain ⟨hlo, hhi⟩ := ha
  have hblo := hb.2
  have hm' : (2 : ℕ) ^ (m + 1) ≤ 2 ^ (r + 1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).2 (by omega)
  have he : (2 : ℕ) ^ (r + 2) = 2 ^ (r + 1) * 2 := pow_succ _ _
  omega

private theorem ordered_labels {r m s n a b u v : ℕ}
    (hm : m ≤ r) (hn : n ≤ s) (ha : InBand r a) (hb : InBand m b)
    (hu : InBand s u) (hv : InBand n v) (hs : a + b = u + v)
    (htag : signedLabel r + signedLabel m = signedLabel s + signedLabel n) :
    r = s ∧ m = n := by
  obtain ⟨hrlo, hrhi⟩ := ordered_sum_bounds hm ha hb
  obtain ⟨hslo, hshi⟩ := ordered_sum_bounds hn hu hv
  refine labels_of_nearby_maxima hm hn ?_ ?_ htag
  · by_contra hn'
    have hpow : (2 : ℕ) ^ (s + 2) ≤ 2 ^ r :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).2 (by omega)
    omega
  · by_contra hn'
    have hpow : (2 : ℕ) ^ (r + 2) ≤ 2 ^ s :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).2 (by omega)
    omega

/-- Equal code sums recover the ordinary sum and the unordered dyadic labels
for positive inputs at any scales i,j,k,l bounded by the same cutoff J. -/
theorem decode {J i j k l a b u v : ℕ} (hJ : 0 < J)
    (hi : i ≤ J) (hj : j ≤ J) (hk : k ≤ J) (hl : l ≤ J)
    (ha : InBand i a) (hb : InBand j b) (hu : InBand k u) (hv : InBand l v)
    (he : encode J a + encode J b = encode J u + encode J v) :
    a + b = u + v ∧ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
  unfold encode at he
  rw [Nat.log_eq_of_pow_le_of_lt_pow ha.1 ha.2, Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2,
    Nat.log_eq_of_pow_le_of_lt_pow hu.1 hu.2, Nat.log_eq_of_pow_le_of_lt_pow hv.1 hv.2] at he
  obtain ⟨hs, ht⟩ := pack_sum_parts hJ hi hj hk hl he
  refine ⟨hs, ?_⟩
  rcases le_total j i with hij | hij <;> rcases le_total l k with hkl | hkl
  · exact Or.inl (ordered_labels hij hkl ha hb hu hv hs ht)
  · exact Or.inr (ordered_labels hij hkl ha hb hv hu (by omega) (by omega))
  · obtain ⟨hjk, hil⟩ := ordered_labels hij hkl hb ha hu hv (by omega) (by omega)
    exact Or.inr ⟨hil, hjk⟩
  · obtain ⟨hjl, hik⟩ := ordered_labels hij hkl hb ha hv hu (by omega) (by omega)
    exact Or.inl ⟨hik, hjl⟩

theorem encode_injective_on (J : ℕ) (hJ : 0 < J) :
    Set.InjOn (encode J) {x : ℕ | Nat.log 2 x ≤ J} := by
  intro x hx y hy he
  have hx' : Nat.log 2 x ≤ J := hx
  have hy' : Nat.log 2 y ≤ J := hy
  have dx := digit_bound hJ hx'
  have dy := digit_bound hJ hy'
  unfold encode pack at he
  exact high_digit (C := width J) (by unfold width; omega) (by unfold width; omega) he

theorem encode_size {J x : ℕ} (hJ : 0 < J) (hx : Nat.log 2 x ≤ J) :
    width J * x ≤ encode J x ∧ encode J x ≤ width J * x + (2 * J - 1) := by
  have h := digit_bound hJ hx
  unfold encode pack
  omega

/-- The centered integer form of the finite codec. -/
def signedCode (J x : ℕ) : ℤ :=
  (width J : ℤ) * (x : ℤ) + signedLabel (Nat.log 2 x)

theorem cast_encode {J x : ℕ} (hx : Nat.log 2 x ≤ J) :
    ((encode J x : ℕ) : ℤ) = signedCode J x + (offset J : ℤ) := by
  unfold encode pack signedCode
  rw [Nat.cast_add, Nat.cast_mul, cast_digit hx]
  ring

/-- Centering by a common offset preserves the decoding conclusions. -/
theorem decode_signed {J i j k l a b u v : ℕ} (hJ : 0 < J)
    (hi : i ≤ J) (hj : j ≤ J) (hk : k ≤ J) (hl : l ≤ J)
    (ha : InBand i a) (hb : InBand j b) (hu : InBand k u) (hv : InBand l v)
    (he : signedCode J a + signedCode J b = signedCode J u + signedCode J v) :
    a + b = u + v ∧ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
  have la := Nat.log_eq_of_pow_le_of_lt_pow ha.1 ha.2
  have lb := Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2
  have lu := Nat.log_eq_of_pow_le_of_lt_pow hu.1 hu.2
  have lv := Nat.log_eq_of_pow_le_of_lt_pow hv.1 hv.2
  have ea := cast_encode (show Nat.log 2 a ≤ J by simpa only [la] using hi)
  have eb := cast_encode (show Nat.log 2 b ≤ J by simpa only [lb] using hj)
  have eu := cast_encode (show Nat.log 2 u ≤ J by simpa only [lu] using hk)
  have ev := cast_encode (show Nat.log 2 v ≤ J by simpa only [lv] using hl)
  exact decode hJ hi hj hk hl ha hb hu hv (by omega)

theorem horizon_113 : width 113 = 451 ∧ offset 113 = 113 := by decide

end Erdos39.FiniteCodec
