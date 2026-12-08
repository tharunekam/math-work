import lemmas.SunBaseNineBudget
import lemmas.SunBaseNineSuccessor
import lemmas.SunBaseNineSourcePrimes

/-! The fixed coordinate modulus for the 43 moving rows of the 3,125
construction, using the actual source primes and the odd valuations on the
chosen successor paths. -/

namespace SunBaseNine.CoverBudget
open SunBaseNineCover Budget
open PrimitiveSelector.Truncation

abbrev ActiveRow := {r : Row // r ∈ activeRows}

theorem listed (r : ActiveRow) : r.val ∈ rows :=
  (List.mem_filter.mp r.property).1

def rowSeed (r : ActiveRow) : Seed :=
  ⟨r.val.prime, SunBaseNinePratt.source_prime_by_divisors (listed r),
    (source_data _ (listed r)).2.2.2.2.1⟩

noncomputable def level {p q : Nat} (e : Edge p q) : Nat :=
  Classical.choose e.valuation

noncomputable def cofactor {p q : Nat} (e : Edge p q) : Nat :=
  Classical.choose (Classical.choose_spec e.valuation)

/-- The digit lift and the size estimate use the very same odd valuation. -/
theorem valuation_spec {p q : Nat} (e : Edge p q) :
    q.Coprime (cofactor e) ∧ 9^p = 1+q^(2*level e+1)*cofactor e ∧
      q^(2*level e+2) ≤ 3^(2*p) :=
  Classical.choose_spec (Classical.choose_spec e.valuation)

noncomputable def rowChain (r : ActiveRow) : Chain where
  period := r.val.period
  vertex i := (chain (rowSeed r) i).val
  weight i := (chain (rowSeed r) (i+1)).val ^ (2*level (chain_edge (rowSeed r) i)+2)
  period_pos := (source_data _ (listed r)).1
  nontrivial i := (chain (rowSeed r) i).property.1.1
  growth i := Nat.le_trans (Nat.le_succ _) (chain_edge (rowSeed r) i).growth
  weight_bound i := (valuation_spec (chain_edge (rowSeed r) i)).2.2

noncomputable def forest := activeRows.attach.map rowChain

theorem forest_length : forest.length = 43 := by
  simpa only [forest, List.length_map, List.length_attach] using activeRows_length

/-- Includes 8, 81, the 35 finite blocker squares, 11 squared, the 43 other
source squares, and the actual successor powers through each first crossing. -/
noncomputable def coordinateModulus (E : Nat) := modulus fixedModulus forest E

theorem progression_modulus_dvd (E : Nat) : SunChannel3125.M ∣ coordinateModulus E := by
  dsimp only [coordinateModulus, modulus, fixedModulus]
  rw [Nat.mul_assoc]
  exact Nat.dvd_mul_right .. 

theorem actual_cutoffs_budget (D : Nat) :
    ∃ E₀, ∀ E ≥ E₀,
      (∀ r : ActiveRow, Stops (rowChain r) E (cutoff (rowChain r) E)) ∧
      coordinateModulus E ^ D < 2 ^ E := by
  obtain ⟨A,ha⟩ := simultaneous_stops forest
  obtain ⟨B,hb⟩ := simultaneous_budget fixedModulus forest D
  refine ⟨max A B, ?_⟩
  intro E large
  refine ⟨fun r => ha E (Nat.le_trans (Nat.le_max_left ..) large) (rowChain r) ?_,
    hb E (Nat.le_trans (Nat.le_max_right ..) large)⟩
  exact List.mem_map.mpr ⟨r, List.mem_attach .., rfl⟩

theorem actual_modulus_lt_two_pow :
    ∃ E₀, ∀ E ≥ E₀, coordinateModulus E < 2^E := by
  obtain ⟨E₀,h⟩ := actual_cutoffs_budget 1
  exact ⟨E₀, fun E he => by simpa only [Nat.pow_one] using (h E he).2⟩

#print axioms valuation_spec
#print axioms forest_length
#print axioms progression_modulus_dvd
#print axioms actual_cutoffs_budget
#print axioms actual_modulus_lt_two_pow
end SunBaseNine.CoverBudget
