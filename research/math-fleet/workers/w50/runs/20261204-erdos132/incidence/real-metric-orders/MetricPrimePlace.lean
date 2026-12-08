import MetricPhaseTrace
import PrimeFieldTrace

namespace Erdos132.MetricPrimePlace

open Erdos132.MetricPhaseTrace

/-- A prime-field map on the real traces lifts to an actual valuation on
the original ambient field, simultaneously for every input phase. -/
theorem lift {K : Type*} [Field K] (S : Set K) (p : ℕ) (small : p = 2 ∨ p = 3)
    (φ : traceRing S →+* ZMod p) :
    ∃ V : ValuationSubring K, (p : IsLocalRing.ResidueField V) = 0 ∧
      ∀ u ∈ S, u ≠ 0 → ∃ a : V, (a : K) = u ∧
        (IsLocalRing.residue V a) ^ (p + 1) = 1 := by
  have hp : p.Prime := by rcases small with rfl | rfl <;> decide
  letI : Fact p.Prime := ⟨hp⟩
  let T := traceRing S
  have proper : RingHom.ker φ ≠ ⊤ := by
    intro eq
    have h : (1 : T) ∈ RingHom.ker φ := by rw [eq]; exact Submodule.mem_top
    have z : φ 1 = 0 := h
    simpa using z
  obtain ⟨V, sub, killed⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker φ) proper
  let f : T →+* V := T.subtype.codRestrict V.toSubring (fun x => sub x.property)
  let red := IsLocalRing.residue V
  have kill (x : T) (hx : x ∈ RingHom.ker φ) : red (f x) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    exact killed ⟨x, hx, rfl⟩
  have pker : (p : T) ∈ RingHom.ker φ := by
    change φ (p : T) = 0
    simp
  have pzero : (p : IsLocalRing.ResidueField V) = 0 := by
    simpa only [map_natCast] using kill (p : T) pker
  letI : CharP (IsLocalRing.ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp).2 pzero
  refine ⟨V, pzero, ?_⟩
  intro u hu hn
  have hT : u + u⁻¹ ∈ T := Subring.subset_closure ⟨u, hu, rfl⟩
  have hv := trace_in_valuation_ring V u (sub hT)
  let a : V := ⟨u, hv.1⟩
  let b : V := ⟨u⁻¹, hv.2⟩
  let t : T := ⟨u + u⁻¹, hT⟩
  have ab : a * b = 1 := Subtype.ext (mul_inv_cancel₀ hn)
  have rab : red a * red b = 1 := by simpa only [map_mul, map_one] using congrArg red ab
  have nz : red a ≠ 0 := by
    intro z
    rw [z, zero_mul] at rab
    exact zero_ne_one rab
  have inv : red b = (red a)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff nz).2
    simpa only [mul_comm] using rab
  have tker : t ^ p - t ∈ RingHom.ker φ := by
    change φ (t ^ p - t) = 0
    rw [map_sub, map_pow, ZMod.pow_card, sub_self]
  have fixed : (red (f t)) ^ p = red (f t) := by
    simpa only [map_sub, map_pow, sub_eq_zero] using kill _ tker
  have split : f t = a + b := Subtype.ext rfl
  rw [split, map_add, inv] at fixed
  refine ⟨a, rfl, ?_⟩
  rcases small with rfl | rfl
  · exact Erdos132.PrimeFieldTrace.dyadic nz fixed
  · exact Erdos132.PrimeFieldTrace.ternary nz fixed

#print axioms lift

end Erdos132.MetricPrimePlace
