import OMAStatements.S_oeis_a401119
import Mathlib

/-! Binary Fourier sums, with integer coefficients and arbitrary multiplicities
of the frequency map. No complex analysis or estimate on curves is used. -/
namespace MathFleet.W23.A401119
open scoped BigOperators

variable {K I : Type*}

def kloSpectral [Field K] [Fintype I] (χ : K → ℤ) (g : I → K) (f : I → ℤ) (a : K) : ℤ :=
  ∑ i, f i * χ (a * g i)

def kloCorrelation [Field K] [Fintype K] (f : K → ℤ) (t : K) : ℤ :=
  ∑ x, f x * f (t+x)

theorem klo_add_zero_iff [Field K] [CharP K 2] (u v : K) : u+v=0 ↔ u=v := by
  constructor
  · intro h
    calc
      u=(u+v)+v := (CharTwo.add_cancel_right u v).symm
      _=v := by rw [h,zero_add]
  · rintro rfl
    exact CharTwo.add_self_eq_zero _

theorem klo_sign_square [Field K] [CharP K 2] {χ : K → ℤ} (h0 : χ 0=1)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (x : K) : χ x ^ 2=1 := by
  rw [pow_two, ← ha, CharTwo.add_self_eq_zero, h0]

theorem klo_spectral_square_expand [Field K] [Fintype I] (χ : K → ℤ) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (g : I → K) (f : I → ℤ) (a : K) :
    (kloSpectral χ g f a)^2 = ∑ i, ∑ j, f i*f j*χ (a*(g i+g j)) := by
  rw [kloSpectral,pow_two,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add,ha]
  ring

theorem klo_spectral_second_moment [Field K] [CharP K 2] [Fintype K] [Fintype I] [DecidableEq K] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (ho : ∀ t, (∑ a : K, χ (a*t))=if t=0 then (Fintype.card K : ℤ) else 0)
    (g : I → K) (f : I → ℤ) :
    (∑ a : K, (kloSpectral χ g f a)^2) =
      (Fintype.card K : ℤ) * ∑ i, ∑ j, if g i=g j then f i*f j else 0 := by
  calc
    _ = ∑ a : K, ∑ i, ∑ j, f i*f j*χ (a*(g i+g j)) := by
      apply Finset.sum_congr rfl
      exact fun a _ => klo_spectral_square_expand χ ha g f a
    _ = ∑ i, ∑ j, f i*f j*(∑ a : K, χ (a*(g i+g j))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [ho,klo_add_zero_iff]
      split_ifs <;> ring

theorem klo_parseval [Field K] [CharP K 2] [Fintype K] [DecidableEq K] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (ho : ∀ t, (∑ a : K, χ (a*t))=if t=0 then (Fintype.card K : ℤ) else 0)
    (f : K → ℤ) :
    (∑ a : K, (kloSpectral χ id f a)^2) = (Fintype.card K : ℤ) * ∑ i, (f i)^2 := by
  rw [klo_spectral_second_moment χ ha ho]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [pow_two]

theorem klo_fourier_square_as_correlation [Field K] [CharP K 2] [Fintype K] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) (f : K → ℤ) (a : K) :
    (kloSpectral χ id f a)^2 = kloSpectral χ id (kloCorrelation f) a := by
  calc
    _ = ∑ x, ∑ y, f x * f y * χ (a*(x+y)) := klo_spectral_square_expand χ ha id f a
    _ = ∑ x, ∑ t, f x * f (t+x) * χ (a*t) := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      calc
        _ = ∑ t, f x * f (t+x) * χ (a*(x+(t+x))) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [add_comm x (t+x),CharTwo.add_cancel_right]
        _ = _ := (Equiv.addRight x).sum_comp (fun y : K => f x * f y * χ (a*(x+y)))
    _ = _ := by
      rw [Finset.sum_comm]
      unfold kloSpectral kloCorrelation
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_mul]

theorem klo_fourier_fourth_as_correlation [Field K] [CharP K 2] [Fintype K] [DecidableEq K] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (ho : ∀ t, (∑ a : K, χ (a*t))=if t=0 then (Fintype.card K : ℤ) else 0)
    (f : K → ℤ) :
    (∑ a : K, (kloSpectral χ id f a)^4) =
      (Fintype.card K : ℤ) * ∑ t, (kloCorrelation f t)^2 := by
  calc
    _ = ∑ a : K, (kloSpectral χ id (kloCorrelation f) a)^2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← klo_fourier_square_as_correlation χ ha]
      ring
    _ = _ := klo_parseval χ ha ho _

end MathFleet.W23.A401119
