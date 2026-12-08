import Mathlib

namespace Erdos132.MetricPhaseTrace

variable {K : Type*} [Field K]

def traceRing (S : Set K) : Subring K :=
  Subring.closure ((fun u : K => u + u⁻¹) '' S)

theorem trace_in_valuation_ring (V : ValuationSubring K) (u : K) (h : u + u⁻¹ ∈ V) :
    u ∈ V ∧ u⁻¹ ∈ V := by
  rcases V.mem_or_inv_mem u with hu | hi
  · have z := V.toSubring.sub_mem h hu
    rw [show u + u⁻¹ - u = u⁻¹ by ring] at z
    exact ⟨hu, z⟩
  · have z := V.toSubring.sub_mem h hi
    rw [show u + u⁻¹ - u⁻¹ = u by ring] at z
    exact ⟨z, hi⟩

theorem place_from_trace_nonunit (S : Set K) (p : ℕ)
    (hp : ¬ IsUnit (p : traceRing S)) :
    ∃ V : ValuationSubring K, (p : K) ∈ V.nonunits ∧
      ∀ u ∈ S, u ∈ V ∧ u⁻¹ ∈ V := by
  let J : Ideal (traceRing S) := Ideal.span ({(p : traceRing S)} : Set (traceRing S))
  have proper : J ≠ ⊤ := fun h => hp (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨V, hV, hJ⟩ := Ideal.image_subset_nonunits_valuationSubring J proper
  have hmem : (p : traceRing S) ∈ J := Ideal.subset_span (by simp)
  refine ⟨V, hJ ⟨(p : traceRing S), hmem, by simp⟩, ?_⟩
  intro u hu
  apply trace_in_valuation_ring
  apply hV
  exact Subring.subset_closure ⟨u, hu, rfl⟩

theorem equal_norm_trace (x y X Y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (lengths : x * X = y * Y) :
    (x / y + (x / y)⁻¹) * (y * Y) = x * Y + y * X := by
  rw [inv_div, add_mul]
  have left : x / y * (y * Y) = x * Y := by field_simp [hy] <;> ring
  have right : y / x * (y * Y) = y * X := by
    rw [← lengths]
    field_simp [hx] <;> ring
  rw [left, right]

theorem four_squared_distances (a b c d A B C D : K) :
    (a - d) * (A - D) + (b - c) * (B - C) -
        (a - c) * (A - C) - (b - d) * (B - D) =
      (a - b) * (C - D) + (c - d) * (A - B) := by ring

open scoped ComplexConjugate

theorem physical_trace (a b c d : ℂ) (hab : a ≠ b) (hcd : c ≠ d)
    (heq : Complex.normSq (a - b) = Complex.normSq (c - d)) :
    ((a - b) / (c - d) + ((a - b) / (c - d))⁻¹) * (Complex.normSq (c - d) : ℂ) =
      (Complex.normSq (a - d) : ℂ) + (Complex.normSq (b - c) : ℂ) -
        (Complex.normSq (a - c) : ℂ) - (Complex.normSq (b - d) : ℂ) := by
  have factor (x y : ℂ) :
      (x - y) * (conj x - conj y) = (Complex.normSq (x - y) : ℂ) := by
    rw [← map_sub, Complex.mul_conj]
  have lengths : (a - b) * (conj a - conj b) = (c - d) * (conj c - conj d) := by
    rw [factor, factor, heq]
  have h := equal_norm_trace (a - b) (c - d) (conj a - conj b) (conj c - conj d)
    (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd) lengths
  have q := four_squared_distances a b c d (conj a) (conj b) (conj c) (conj d)
  simp only [factor] at h q
  exact h.trans q.symm

#print axioms physical_trace
#print axioms trace_in_valuation_ring
#print axioms place_from_trace_nonunit
#print axioms equal_norm_trace
#print axioms four_squared_distances

end Erdos132.MetricPhaseTrace
