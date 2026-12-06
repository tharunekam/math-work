import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
import W51FinitePopulation

/-! Converse to the prize kit's noSeed_GE2_of_massBoundFun, using the
kit's exact finite-word, binary-population, and zero-phase definitions. -/
namespace W51.SponsorGE2

open Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
open W51.FinitePopulation

private def population (n h : Nat) := wtH h n
private def accepts (n m : Nat) := GE2 (tr n) m

private theorem counts : Counts population := by
  constructor
  · intro n; rfl
  · intro n h
    change wtH h n+(if n.testBit h=true then 1 else 0)=wtH h n+(n.testBit h).toNat
    cases n.testBit h <;> rfl

private theorem closed : Closed accepts := by
  rintro n a b le ⟨⟨zero,odd,gap⟩,run⟩
  exact ⟨⟨fun pos => zero (by omega),fun j small => odd j (by omega),
    fun j small => gap j (by omega)⟩,fun t small => run t (by omega)⟩

private theorem local_prefix : Local accepts := by
  intro n y m agree valid
  refine prefixDet_GE2 (tr n) (tr y) m ?_ valid
  intro t small
  exact iter_agree t (2*m) agree 0 (by omega)

private theorem zero_count (n m : Nat) : Zc (tr n) m≤m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [Zc]
    split <;> omega

theorem mass_fun_of_no_seed (empty : NoSeedGE2) : ∃ g : Nat → Nat, MassBoundFunP GE2 g := by
  obtain ⟨g,h⟩ := distinguished_bound counts closed local_prefix empty
    (fun n m => Zc (tr n) m) zero_count
  exact ⟨g,fun m y _ valid => h y m valid⟩

theorem no_seed_iff_mass_fun : NoSeedGE2 ↔ ∃ g : Nat → Nat, MassBoundFunP GE2 g := by
  refine ⟨mass_fun_of_no_seed,?_⟩
  rintro ⟨g,bound⟩
  exact noSeed_GE2_of_massBoundFun g bound

theorem no_seed_iff_horizon_fun :
    NoSeedGE2 ↔ ∃ g : Nat → Nat, ∀ n m, GE2 (tr n) m → m<g (wtH (2*m) n) :=
  no_seed_iff_horizon counts closed local_prefix

#print axioms mass_fun_of_no_seed
#print axioms no_seed_iff_mass_fun
#print axioms no_seed_iff_horizon_fun
end W51.SponsorGE2
