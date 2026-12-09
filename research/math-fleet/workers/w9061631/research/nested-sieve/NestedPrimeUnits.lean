import NestedFixedDivisor
import Mathlib.Data.Nat.Totient

/-! Exact local counts among reduced residue classes for the first nested
divisor hypothesis. These counts apply to primes greater than the modulus. -/

namespace SierpinskiNestedSieve

noncomputable def unitResidues (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.map ⟨fun u : (ZMod m)ˣ => (u : ZMod m), Units.val_injective⟩

private theorem mem_unitResidues {m : ℕ} [NeZero m] (x : ZMod m) :
    x ∈ unitResidues m ↔ IsUnit x := by
  classical
  constructor
  · intro hx
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hx
    change (u : ZMod m) = x at hu
    exact hu ▸ u.isUnit
  · rintro ⟨u,rfl⟩
    exact Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩

theorem allFixedResidues_unit {m T : ℕ} [NeZero m] (conductor : m+1 = 5*T) :
    allFixedResidues m T ⊆ unitResidues m := by
  classical
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  apply (mem_unitResidues _).mpr
  apply IsUnit.neg
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  have co : (m+1).Coprime m := Nat.coprime_self_add_left.mpr (by simp)
  have divides : 5*v ∣ m+1 := by
    rw [conductor]
    exact mul_dvd_mul_left 5 (Nat.mem_divisors.mp hv).1
  exact co.coprime_dvd_left divides

/-- The exact number of surviving reduced classes is Euler's totient of the
modulus less the number of divisors of (m+1)/5. -/
theorem fixed_reduced_card {m T : ℕ} [NeZero m] (conductor : m+1 = 5*T) :
    (unitResidues m \ allFixedResidues m T).card = m.totient - T.divisors.card := by
  classical
  rw [Finset.card_sdiff_of_subset (allFixedResidues_unit conductor),
    allFixedResidues_card conductor]
  simp only [unitResidues,Finset.card_map,Finset.card_univ,ZMod.card_units_eq_totient]

theorem prime_mem_fixed_reduced {m T p : ℕ} [NeZero m] (conductor : m+1 = 5*T)
    (prime : p.Prime) (large : m<p) (nested : free p) :
    (p : ZMod m) ∈ unitResidues m \ allFixedResidues m T := by
  classical
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_unitResidues _).mpr
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply prime.coprime_iff_not_dvd.mpr
    intro divides
    exact large.not_ge (Nat.le_of_dvd (NeZero.pos m) divides)
  · intro belongs
    obtain ⟨u,upos,divides,failed⟩ := (fixedWitness_iff conductor).mpr belongs
    exact nested u m upos (NeZero.pos m) divides failed

end SierpinskiNestedSieve
