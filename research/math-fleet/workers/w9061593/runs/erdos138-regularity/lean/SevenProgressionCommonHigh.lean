import SevenProgressionHighBand

open Finset
open scoped goldenRatio

namespace A154258.SevenProgression

/-- Fewer than fifteen original indices leave a whole length-sixteen band empty. -/
theorem exists_empty_band {I : Type*} [Fintype I] (capacity : Fintype.card I < 15)
    (n : ℕ) (exponent : I → ℕ) :
    ∃ j < 15, ∀ i, exponent i < n + 20 + 16*j ∨ n + 36 + 16*j ≤ exponent i := by
  classical
  let slot (i : I) := (exponent i - (n+20))/16
  let occupied := Finset.univ.image slot
  have card : occupied.card ≤ Fintype.card I := by
    simpa only [occupied,Finset.card_univ] using
      (Finset.card_image_le (f := slot) (s := (Finset.univ : Finset I)))
  have free : ∃ j ∈ Finset.range 15, j ∉ occupied := by
    by_contra! all
    have sub : Finset.range 15 ⊆ occupied := fun j hj => all j hj
    have hc := Finset.card_le_card sub
    rw [Finset.card_range] at hc
    omega
  obtain ⟨j,jr,absent⟩ := free
  refine ⟨j, Finset.mem_range.mp jr, ?_⟩
  intro i
  have hm : slot i ∈ occupied := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have excluded : (exponent i - (n+20))/16 ≠ j := fun eq => absent (eq ▸ hm)
  omega

/-- In any seven genuine Fibonacci shifts forming an arithmetic progression at scale φ^n,
there exists one empty band simultaneously for all fourteen physical exponents. All seven
high sums above this one band agree exactly with the first high sum. -/
theorem seven_original_rows_common_high (s t : Fin 7 → ℕ) (n : ℕ) (x d : ℝ)
    (nonneg : 0 ≤ d) (step : d < φ^(n+1))
    (arithmetic : ∀ i : Fin 7, (Nat.fib (s i) : ℝ) + (Nat.fib (t i) : ℝ)^2 =
      x + (i.val : ℝ)*d) :
    ∃ j < 15, ∀ i : Fin 7,
      (s i < n+20+16*j ∨ n+36+16*j ≤ s i) ∧
      (2*t i < n+20+16*j ∨ n+36+16*j ≤ 2*t i) ∧
      originalHigh (n+36+16*j) (s i) (t i) = originalHigh (n+36+16*j) (s 0) (t 0) := by
  let e (u : Fin 7 × Bool) := if u.2 then s u.1 else 2*t u.1
  obtain ⟨j,jlt,empty⟩ := exists_empty_band (I := Fin 7 × Bool) (by decide) n e
  have ordinary (i : Fin 7) : s i < n+20+16*j ∨ n+36+16*j ≤ s i := by
    simpa only [e,if_true] using empty (i,true)
  have squared (i : Fin 7) : 2*t i < n+20+16*j ∨ n+36+16*j ≤ 2*t i := by
    simpa only [e,Bool.false_eq_true,if_false] using empty (i,false)
  refine ⟨j,jlt,?_⟩
  intro i
  refine ⟨ordinary i,squared i,?_⟩
  have diff : |((Nat.fib (s i) : ℝ) + (Nat.fib (t i) : ℝ)^2) -
      ((Nat.fib (s 0) : ℝ) + (Nat.fib (t 0) : ℝ)^2)| ≤ 6*d := by
    rw [arithmetic i, arithmetic 0]
    have first : x + (i.val : ℝ)*d - (x + (((0 : Fin 7).val : ℕ) : ℝ)*d) = (i.val : ℝ)*d := by
      simp
    rw [first,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) nonneg)]
    have cap : (i.val : ℝ) ≤ 6 := by
      exact_mod_cast (show i.val ≤ 6 by omega)
    exact mul_le_mul_of_nonneg_right cap nonneg
  exact original_high_equal_on_band (n := n) (k := n+20+16*j) (d := d) (by omega) (by omega)
    step ((ordinary i).imp Nat.le_of_lt id) ((squared i).imp Nat.le_of_lt id)
    ((ordinary 0).imp Nat.le_of_lt id) ((squared 0).imp Nat.le_of_lt id) diff

end A154258.SevenProgression
