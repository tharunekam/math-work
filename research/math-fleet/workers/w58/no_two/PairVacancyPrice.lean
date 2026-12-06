import OppositePairResidual

/-! Vacancy on a sample of an actual cube when the opposite-pair flags factor. -/

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.PairVacancyPrice

open OppositePairResidual

abbrev Cube (n : ℕ) := Fin n → Bool

def bit {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i : Fin n) : ℝ :=
  (NoTwoDegree.edge H x i : ℝ)

def parallelMass {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j : Fin n) : ℝ :=
  bit H x i + bit H (NoTwoDegree.flip x j) i

def zeroPair {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j : Fin n) : ℝ :=
  (1 - bit H x i) * (1 - bit H (NoTwoDegree.flip x j) i)

private theorem bit_nonneg {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i : Fin n) :
    0 ≤ bit H x i := Nat.cast_nonneg _

private theorem bit_le_one {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i : Fin n) :
    bit H x i ≤ 1 := by
  change (NoTwoDegree.edge H x i : ℝ) ≤ 1
  exact_mod_cast NoTwoDegree.edge_le_one H x i

private theorem zeroPair_nonneg {n : ℕ} (H : SimpleGraph (Cube n))
    (x : Cube n) (i j : Fin n) : 0 ≤ zeroPair H x i j :=
  mul_nonneg (sub_nonneg.mpr (bit_le_one H x i))
    (sub_nonneg.mpr (bit_le_one H (NoTwoDegree.flip x j) i))

private theorem zeroPair_upper {n : ℕ} (H : SimpleGraph (Cube n))
    (x : Cube n) (i j : Fin n) :
    2 * zeroPair H x i j ≤ 2 - parallelMass H x i j := by
  have h1 := mul_nonneg (bit_nonneg H x i)
    (sub_nonneg.mpr (bit_le_one H (NoTwoDegree.flip x j) i))
  have h2 := mul_nonneg (bit_nonneg H (NoTwoDegree.flip x j) i)
    (sub_nonneg.mpr (bit_le_one H x i))
  unfold zeroPair parallelMass
  nlinarith only [h1, h2]

private theorem zeroPair_identity {n : ℕ} (H : SimpleGraph (Cube n))
    (x : Cube n) (i j : Fin n) :
    zeroPair H x i j = 1 - parallelMass H x i j + pairFlag H x i j := by
  simp only [zeroPair, parallelMass, bit, pairFlag, Nat.cast_mul]
  ring

variable {K : Type*} [Fintype K]

private theorem mean_nonnegative {f : K → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

variable [Nonempty K]

private theorem mean_const_one_sub_add (f g : K → ℝ) :
    mean (fun x => 1 - f x + g x) = 1 - mean f + mean g := by
  have hc : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, add_div, sub_div, div_self hc]

private theorem mean_pair_upper {z m : K → ℝ} (h : ∀ x, 2 * z x ≤ 2 - m x) :
    2 * mean z ≤ 2 - mean m := by
  have hc : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun x _ => h x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold mean
  calc
    2 * ((∑ x, z x) / Fintype.card K) = (2 * ∑ x, z x) / Fintype.card K :=
      (mul_div_assoc _ _ _).symm
    _ ≤ ((Fintype.card K : ℝ) * 2 - ∑ x, m x) / Fintype.card K :=
      (div_le_div_iff_of_pos_right hc).mpr hs
    _ = 2 - (∑ x, m x) / Fintype.card K := by
      rw [sub_div, mul_comm (Fintype.card K : ℝ) 2, mul_div_cancel_right₀ _ hc.ne']

private theorem price_left {a b z t : ℝ}
    (ha : 0 ≤ a) (hz : 0 ≤ z) (he : z = 1 - a) (ht : 2*t ≤ 2-b) :
    (a+b)/2 + z*t - 1 ≤ (max (a-1) 0 + max (b-1) 0)/2 := by
  have hp := mul_le_mul_of_nonneg_left ht hz
  have ha1 : 0 ≤ 1-a := by linarith only [hz, he]
  rw [he] at hp
  rw [he]
  by_cases hb : b ≤ 1
  · have hs := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hb)
    nlinarith only [hp, hs, le_max_right (a-1) 0, le_max_right (b-1) 0]
  · have hb' : 0 ≤ b-1 := by linarith only [hb]
    have hs := mul_nonneg ha1 hb'
    nlinarith only [hp, hs, le_max_right (a-1) 0, le_max_left (b-1) 0]

/-- On any finite vertex sample, independence of the two occupied-pair
flags and of the two empty-pair flags controls the vacancy by the positive
parts of the mean directional sums. -/
theorem cube_fiber_price {n : ℕ} (H : SimpleGraph (Cube n))
    (hf : ¬ cycleGraph 4 ⊑ H) (sample : K → Cube n) {i j : Fin n} (hij : i ≠ j)
    (hoccupied : mean (fun x => pairFlag H (sample x) i j * pairFlag H (sample x) j i) =
      mean (fun x => pairFlag H (sample x) i j) * mean (fun x => pairFlag H (sample x) j i))
    (hempty : mean (fun x => zeroPair H (sample x) i j * zeroPair H (sample x) j i) =
      mean (fun x => zeroPair H (sample x) i j) * mean (fun x => zeroPair H (sample x) j i)) :
    let a := mean (fun x => parallelMass H (sample x) i j)
    let b := mean (fun x => parallelMass H (sample x) j i)
    (a+b)/2 + mean (fun x => zeroPair H (sample x) i j * zeroPair H (sample x) j i) - 1 ≤
      (max (a-1) 0 + max (b-1) 0)/2 := by
  let m (s t : Fin n) := mean fun x => parallelMass H (sample x) s t
  let z (s t : Fin n) := mean fun x => zeroPair H (sample x) s t
  let o (s t : Fin n) := mean fun x => pairFlag H (sample x) s t
  have hm (s t : Fin n) : 0 ≤ m s t := mean_nonnegative fun x =>
    add_nonneg (bit_nonneg H (sample x) s) (bit_nonneg H (NoTwoDegree.flip (sample x) t) s)
  have hz (s t : Fin n) : 0 ≤ z s t := mean_nonnegative fun x => zeroPair_nonneg H (sample x) s t
  have hu (s t : Fin n) : 2 * z s t ≤ 2 - m s t :=
    mean_pair_upper fun x => zeroPair_upper H (sample x) s t
  have he (s t : Fin n) : z s t = 1 - m s t + o s t := by
    change mean (fun x => zeroPair H (sample x) s t) = _
    simp_rw [zeroPair_identity]
    exact mean_const_one_sub_add _ _
  have ho : o i j * o j i = 0 := by
    change mean (fun x => pairFlag H (sample x) i j) * mean (fun x => pairFlag H (sample x) j i) = 0
    rw [← hoccupied]
    have hd (x : K) := pair_disjoint H hf (sample x) hij
    simp only [hd, mean, Finset.sum_const_zero, zero_div]
  change (m i j + m j i)/2 + _ - 1 ≤ _
  rw [hempty]
  change (m i j + m j i)/2 + z i j * z j i - 1 ≤ _
  rcases mul_eq_zero.mp ho with h | h
  · exact price_left (hm i j) (hz i j) (by simpa only [h, add_zero] using he i j) (hu j i)
  · have h' := price_left (hm j i) (hz j i) (by simpa only [h, add_zero] using he j i) (hu i j)
    simpa only [add_comm (m j i) (m i j), mul_comm (z j i) (z i j),
      add_comm (max (m j i - 1) 0) (max (m i j - 1) 0)] using h'

#print axioms cube_fiber_price

end MathFleet.W58.PairVacancyPrice
