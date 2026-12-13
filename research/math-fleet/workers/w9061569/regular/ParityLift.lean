import Mathlib

namespace Erdos552

open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def parityLiftBit (x : ZMod 4) : ZMod 4 :=
  if x.val % 2 = 1 then 1 else 0

private theorem lift_square (x : ZMod 4) : x * x = parityLiftBit x :=
  (show ∀ y : ZMod 4, y * y = parityLiftBit y by decide) x

private theorem lift_double (x y z : ZMod 4) :
    2 * (x * z * y) = 2 * (parityLiftBit x * z * parityLiftBit y) :=
  (show ∀ a b c : ZMod 4,
      2 * (a * c * b) = 2 * (parityLiftBit a * c * parityLiftBit b) by decide) x y z

theorem parity_lift_square_diag (B : Matrix ι ι (ZMod 4))
    (hB : ∀ i j, B i j = B j i) (i : ι) :
    (B * B) i i = ∑ j, parityLiftBit (B i j) := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hB j i]
  exact lift_square _

theorem parity_lift_form_reduce (A : Matrix ι ι (ZMod 4))
    (hA : ∀ i j, A i j = A j i) (hD : ∀ i, A i i = 0)
    (v : ι → ZMod 4) (s : Finset ι) :
    (∑ i ∈ s, ∑ j ∈ s, v i * A i j * v j) =
    ∑ i ∈ s, ∑ j ∈ s, parityLiftBit (v i) * A i j * parityLiftBit (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc (u : ι → ZMod 4) : (∑ j ∈ s, u a * A a j * u j) =
        ∑ j ∈ s, u j * A j a * u a := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hA a j]
      ring
    have hd : (2 : ZMod 4) * (∑ j ∈ s, v j * A j a * v a) =
        2 * (∑ j ∈ s, parityLiftBit (v j) * A j a * parityLiftBit (v a)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact lift_double (v j) (v a) (A j a)
    simp only [Finset.sum_insert ha, hD a, mul_zero, zero_mul, zero_add,
      Finset.sum_add_distrib]
    rw [hc v, hc (fun i => parityLiftBit (v i)), ih]
    linear_combination hd

theorem parity_lift_sandwich_diag (A B : Matrix ι ι (ZMod 4))
    (hA : ∀ i j, A i j = A j i) (hD : ∀ i, A i i = 0)
    (hB : ∀ i j, B i j = B j i) (i : ι) :
    (B * A * B) i i =
    ∑ j, ∑ k, parityLiftBit (B i j) * A j k * parityLiftBit (B i k) := by
  calc
    (B * A * B) i i = ∑ j, ∑ k, B i k * A k j * B i j := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hB j i]
    _ = ∑ k, ∑ j, B i k * A k j * B i j := Finset.sum_comm
    _ = _ := parity_lift_form_reduce A hA hD (fun j => B i j) Finset.univ

theorem parity_spectrum_square_div {R : Type*} [CommRing R]
    (x E O K : R) (he : K ∣ E) (ho : K ∣ x * O) :
    K ^ 2 ∣ x * (E ^ 2 + x * O ^ 2) := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := ho
  refine ⟨x * a ^ 2 + b ^ 2, ?_⟩
  calc
    x * (E ^ 2 + x * O ^ 2) = x * E ^ 2 + (x * O) ^ 2 := by ring
    _ = K ^ 2 * (x * a ^ 2 + b ^ 2) := by rw [ha, hb]; ring

theorem parity_lift_cancel_two (r : ℤ) (h : 4 ∣ 2 * r) : 2 ∣ r := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by omega⟩

theorem parity_lift_two_rows (r1 r2 a1 a2 b1 b2 z0 z2 z4 : ℤ)
    (ha : 2 ∣ a1 - a2) (hb : 2 ∣ b1 - b2)
    (hr : ¬ 2 ∣ r1 - r2)
    (h1 : 2 ∣ r1 + z0 + z2 * a1 + z4 * b1)
    (h2 : 2 ∣ r2 + z0 + z2 * a2 + z4 * b2) : False := by
  obtain ⟨ka, ha⟩ := ha
  obtain ⟨kb, hb⟩ := hb
  obtain ⟨k1, h1⟩ := h1
  obtain ⟨k2, h2⟩ := h2
  apply hr
  refine ⟨k1 - k2 - z2 * ka - z4 * kb, ?_⟩
  linear_combination h1 - h2 - z2 * ha - z4 * hb

theorem parity_lift_near_band_control (z0 z2 z4 : ℤ)
    (h1 : 2 ∣ 0 + z0 + z2 * 4 + z4 * 16)
    (h2 : 2 ∣ 1 + z0 + z2 * 4 + z4 * 14) : False := by
  exact parity_lift_two_rows 0 1 4 4 16 14 z0 z2 z4
    (by norm_num) (by norm_num) (by norm_num) h1 h2

end Erdos552

#print axioms Erdos552.parity_lift_square_diag
#print axioms Erdos552.parity_lift_form_reduce
#print axioms Erdos552.parity_lift_sandwich_diag
#print axioms Erdos552.parity_spectrum_square_div
#print axioms Erdos552.parity_lift_cancel_two
#print axioms Erdos552.parity_lift_two_rows
#print axioms Erdos552.parity_lift_near_band_control
