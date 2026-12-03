import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

namespace MobiusAlignment

open Polynomial
open scoped Polynomial
noncomputable section

theorem resultant_ne_zero_iff_coprime_of_bound {K : Type*} [Field K]
    (f g : K[X]) (N : ℕ) (hf : f ≠ 0) (hg : g.natDegree ≤ N) :
    f.resultant g f.natDegree N ≠ 0 ↔ IsCoprime f g := by
  have hpad := Polynomial.resultant_add_right_deg f g f.natDegree g.natDegree
    (N - g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg] at hpad
  rw [hpad, Polynomial.coeff_natDegree, mul_ne_zero_iff]
  have hl : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  simp only [pow_ne_zero _ hl, true_and]
  rw [ne_eq, Polynomial.resultant_eq_zero_iff]
  simp [hf]

def goodParameterCertificate {A : Type*} [CommRing A] (F G : A[X]) (d : ℕ) : A :=
  F.coeff d * F.resultant F.derivative d F.derivative.natDegree *
    F.resultant G d G.natDegree

theorem map_goodParameterCertificate_ne_zero_iff {A K : Type*} [CommRing A] [Field K]
    (φ : A →+* K) (F G : A[X]) (d : ℕ)
    (hDeg : (F.map φ).natDegree ≤ d) (hd : 0 < d) :
    φ (goodParameterCertificate F G d) ≠ 0 ↔
      (F.map φ).natDegree = d ∧ (F.map φ).Separable ∧ IsCoprime (F.map φ) (G.map φ) := by
  rw [goodParameterCertificate, map_mul, map_mul, ← Polynomial.coeff_map,
    ← Polynomial.resultant_map_map, ← Polynomial.resultant_map_map,
    ← Polynomial.derivative_map, mul_ne_zero_iff, mul_ne_zero_iff]
  have hn : (F.map φ).natDegree = d → F.map φ ≠ 0 := fun h hz => by simp [hz] at h; omega
  have hd_bound : (F.map φ).derivative.natDegree ≤ F.derivative.natDegree := by
    rw [Polynomial.derivative_map]
    exact Polynomial.natDegree_map_le
  constructor
  · rintro ⟨⟨hc,hs⟩,hg⟩
    have h := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hDeg hc
    refine ⟨h, ?_, ?_⟩
    · exact (Polynomial.separable_def _).mpr
        ((resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) hd_bound).mp (h.symm ▸ hs))
    · exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) Polynomial.natDegree_map_le).mp
        (h.symm ▸ hg)
  · rintro ⟨h,hs,hg⟩
    have hc : (F.map φ).coeff d ≠ 0 := by
      rw [← h, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hn h)
    refine ⟨⟨hc, ?_⟩, ?_⟩
    · rw [← h]
      exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) hd_bound).mpr
        ((Polynomial.separable_def _).mp hs)
    · rw [← h]
      exact (resultant_ne_zero_iff_coprime_of_bound _ _ _ (hn h) Polynomial.natDegree_map_le).mpr hg

end
end MobiusAlignment
