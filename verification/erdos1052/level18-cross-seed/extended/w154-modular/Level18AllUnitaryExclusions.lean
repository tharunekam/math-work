prelude
import Level18W154Bindings
import MathlibOrdinaryBridge
import Extended53RoutePrimeDomain

/-! Exclude all 263 exact level-18 residues at the 53-adic exponent of a unitary perfect number. -/
namespace Level18AllUnitaryExclusions

/-- Every ordered seed in the original table excludes its cofactor's half-period. -/
theorem exclusions {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    {d q : Nat} (entry : (d,q) ∈ ExtendedSeed53.seeds) :
    n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d :=
  Level18W154Transfer.exclusions Level18W154Bindings.equations (Level18W154Bindings.laws h unique)
    (fun w mem p member => Level18MathlibBridge.ordinary (Extended53RoutePrimeDomain.ordinary w mem p member))
    entry

/-- The same obstruction ranges over all cofactors, independently of the choice of a seed prime. -/
theorem forbidden {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (d : Nat) (hd : d ∈ ExtendedSeed53.seeds.map Prod.fst) :
    n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d := by
  obtain ⟨⟨a,q⟩, entry, rfl⟩ := List.mem_map.mp hd
  exact exclusions h unique entry

end Level18AllUnitaryExclusions
