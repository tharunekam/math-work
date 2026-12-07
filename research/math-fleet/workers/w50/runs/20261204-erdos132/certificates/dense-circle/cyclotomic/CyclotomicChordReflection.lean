import CyclotomicSplitModel
import SplitCircleCenter

namespace Erdos132.CyclotomicChordReflection

open Erdos132.SplitCircle

variable {t : ℕ} {K L : Type*} [Field K] [Field L]

theorem power_equality (ht : 0 < t) {z : K} {g : L}
    (hz : IsPrimitiveRoot z t) (hg : IsPrimitiveRoot g t) {a b : ℕ}
    (eqp : g^a=g^b) : z^a=z^b := by
  have m := (hg.isOfFinOrder ht.ne').pow_eq_pow_iff_modEq.mp eqp
  apply (hz.isOfFinOrder ht.ne').pow_eq_pow_iff_modEq.mpr
  simpa only [←hz.eq_orderOf, ←hg.eq_orderOf] using m

theorem power_order {z : K} {g : L}
    (hz : IsPrimitiveRoot z t) (hg : IsPrimitiveRoot g t) (a : ℕ) :
    orderOf (z^a) = orderOf (g^a) := by
  by_cases h : a=0
  · simp [h]
  · rw [orderOf_pow' _ h, orderOf_pow' _ h, ←hz.eq_orderOf, ←hg.eq_orderOf]

theorem square_one (x : K) (hx : x ≠ 0) : square (x,x⁻¹) 1 = chord x := by
  unfold square chord
  simp only [inv_one]
  field_simp [hx] <;> ring

theorem chord_inverse (x : K) : chord x⁻¹ = chord x := by
  unfold chord
  rw [inv_inv]
  ring

/-- A coincident pair of old chord labels in the residue field already
coincides in characteristic zero: the two root ratios agree or are inverse. -/
theorem old_chords_lift (ht : 0<t) {z : K} {g : L}
    (hz : IsPrimitiveRoot z t) (hg : IsPrimitiveRoot g t) {a b : ℕ}
    (eqp : chord (g^a) = chord (g^b)) : chord (z^a) = chord (z^b) := by
  have gn := (hg.isUnit ht.ne').ne_zero
  have zn := (hz.isUnit ht.ne').ne_zero
  have es : square (g^a,(g^a)⁻¹) 1 = square (g^b,(g^b)⁻¹) 1 := by
    rw [square_one _ (pow_ne_zero _ gn),square_one _ (pow_ne_zero _ gn),eqp]
  rcases equal_unit_chords one_ne_zero (pow_ne_zero _ gn) (pow_ne_zero _ gn) es with e | e
  · rw [power_equality ht hz hg e]
  · have pg : g^(a+b)=g^0 := by rw [pow_add,e,one_pow,pow_zero]
    have pz := power_equality ht hz hg pg
    rw [pow_add,pow_zero] at pz
    have inv : (z^a)⁻¹ = z^b := by
      calc
        (z^a)⁻¹ = (z^a)⁻¹ * (z^a*z^b) := by rw [pz,mul_one]
        _ = z^b := by rw [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ zn),one_mul]
    rw [←inv,chord_inverse]

theorem one_chord_lifts (ht : 0<t) {z : K} {g : L}
    (hz : IsPrimitiveRoot z t) (hg : IsPrimitiveRoot g t) {a : ℕ}
    (h2 : (2:L)≠0) (h3 : (3:L)≠0) (eqp : chord (g^a)=1) :
    chord (z^a)=1 := by
  apply chord_one_of_order_six (pow_ne_zero a (hz.isUnit ht.ne').ne_zero)
  rw [power_order hz hg]
  exact chord_one_order_six (pow_ne_zero a (hg.isUnit ht.ne').ne_zero) h2 h3 eqp

theorem chord_one_iff_good_prime {p : ℕ} [Fact p.Prime] (large : 3 < p)
    (ht : 0<t) {z : ℂ} {g : ZMod p} (hz : IsPrimitiveRoot z t)
    (hg : IsPrimitiveRoot g t) (a : ℕ) :
    chord (g^a)=1 ↔ chord (z^a)=1 := by
  have nonzero (b : ℕ) (hb : 0<b) (small : b<p) : (b : ZMod p)≠0 := by
    intro zero
    have div : p∣b := (ZMod.natCast_eq_zero_iff b p).mp zero
    exact (Nat.not_le_of_lt small) (Nat.le_of_dvd hb div)
  constructor
  · apply one_chord_lifts ht hz hg
    · exact_mod_cast nonzero 2 (by decide) (by omega)
    · exact_mod_cast nonzero 3 (by decide) large
  · exact one_chord_lifts ht hg hz (by norm_num) (by norm_num)

#print axioms Erdos132.CyclotomicChordReflection.old_chords_lift
#print axioms Erdos132.CyclotomicChordReflection.one_chord_lifts
#print axioms Erdos132.CyclotomicChordReflection.chord_one_iff_good_prime

end Erdos132.CyclotomicChordReflection
