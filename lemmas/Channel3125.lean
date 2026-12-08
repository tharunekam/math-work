import lemmas.Channel3125Mod
import lemmas.Channel3125Offsets

/-! The finite part of W105's covering construction at second root 3125.
On the specified progression a sub-3125 representation can occur only at
second root 250 and with no factor of two in the first restricted root. -/

namespace SunChannel3125

private theorem squareModEight (x : Nat) :
    x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  have table : ∀ i : Fin 8, i.val^2 % 8 = 0 ∨ i.val^2 % 8 = 1 ∨ i.val^2 % 8 = 4 := by decide
  simpa only [← Nat.pow_mod] using table ⟨x % 8, Nat.mod_lt _ (by decide)⟩

private theorem binaryExponent_lt_two {n a w i x y : Nat} (hn : n % 8 = 7)
    (he : n = (2^a*w)^2 + i^2 + x^2 + y^2) : a < 2 := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : 8 ∣ (2^(2+u)*w)^2 :=
    ⟨2*(2^u*w)^2, by simp [Nat.pow_add, Nat.mul_pow, Nat.mul_assoc]; omega⟩
  have h0 := Nat.mod_eq_zero_of_dvd hd
  have hi := squareModEight i
  have hx := squareModEight x
  have hy := squareModEight y
  omega

private theorem firstExponent_zero {n a w x y : Nat} (hn : n % 8 = 7)
    (he : n = (2^a*w)^2 + 250^2 + x^2 + y^2) : a = 0 := by
  have ha := binaryExponent_lt_two hn he
  by_cases hz : a = 0
  · exact hz
  have ha1 : a = 1 := by omega
  subst a
  have hd : 4 ∣ (2*w)^2 := ⟨w^2, by simp [Nat.mul_pow]⟩
  have hx := squareModEight x
  have hy := squareModEight y
  change n = (2*w)^2 + 62500 + x^2 + y^2 at he
  omega

private theorem threeSquare (b : Nat) : (3^b)^2 = 9^b := by
  change (3^b)^2 = (3^2)^b
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b 2]

/-- Any representation with a smaller second root has exponents
a = 0, c = 1 and d = 3. The exponent of three remains free. -/
theorem small_representation_exponents (t a b c d x y : Nat)
    (he : value t = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2)
    (hs : 2^c*5^d < 3125) : a = 0 ∧ c = 1 ∧ d = 3 := by
  have h7 := value_mod8 t
  have ha := binaryExponent_lt_two h7 he
  have hc := binaryExponent_lt_two (w := 5^d) (i := 2^a*3^b) h7
    (by simpa only [Nat.add_comm ((2^a*3^b)^2) ((2^c*5^d)^2)] using he)
  have hd : d < 5 := by
    apply Nat.lt_of_not_ge
    intro hig
    have hp := Nat.pow_le_pow_right (by decide : 0 < 5) hig
    have hl := Nat.le_mul_of_pos_left (5^d) (Nat.pow_pos (n:=c) (by decide : 0 < 2))
    omega
  have h250 : 2^c*5^d = 250 := by
    by_cases eq : 2^c*5^d = 250
    · exact eq
    by_cases hb : b < 2
    · exact (small_offset_excluded t a b c d x y ha hb hc hd eq he).elim
    · exact (large_exponent_excluded (value t) a b c d x y (value_mod81 t)
        (by omega) hc hd eq he).elim
  rw [h250] at he
  have hz := firstExponent_zero h7 he
  have periodTable : ∀ i : Fin 2, ∀ j : Fin 5,
      2^i.val * 5^j.val = 250 → i.val = 1 ∧ j.val = 3 := by decide
  exact ⟨hz, periodTable ⟨c, hc⟩ ⟨d, hd⟩ h250⟩

theorem progression_strictly_increasing {u v : Nat} (h : u < v) : value u < value v :=
  Nat.add_lt_add_left ((Nat.mul_lt_mul_left (by decide : 0 < M)).mpr h) C

/-- The only remaining sub-3125 channel is a second root of 250 and a
first root which is a pure power of three. Both directions are exact. -/
theorem below_3125_iff (t : Nat) :
    (∃ a b c d x y : Nat,
      value t = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2 ∧ 2^c*5^d < 3125) ↔
    ∃ b x y : Nat, value t = 9^b + 62500 + x^2 + y^2 := by
  constructor
  · rintro ⟨a, b, c, d, x, y, he, hs⟩
    obtain ⟨rfl, rfl, rfl⟩ := small_representation_exponents t a b c d x y he hs
    exact ⟨b, x, y, by simpa [threeSquare] using he⟩
  · rintro ⟨b, x, y, he⟩
    exact ⟨0, b, 1, 3, x, y, by simpa [threeSquare] using he, by decide⟩

end SunChannel3125
