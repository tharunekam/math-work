import Prefix128
import Objective48

namespace MO316208Lift

/-- Unconditional finite verification using the unchanged official adjacent-sum definition. -/
theorem finite_8_128_official (n : Nat) (lo : 7<n) (hi : n≤128) :
    ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0 :=
  finite_8_128 n lo hi

/-- Beyond the checked prefix, the finite gap below the first orbit and the 48 raw orbits suffice. -/
theorem objective_after_128 {start : Nat} (data : Fin 48 → RawOrbit)
    (rest : ∀ n : Nat, 129≤n → n<start →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0)
    (orbitCheck : (List.finRange 48).all (fun r => (data r).check (start+r.val))=true) :
    ∀ n : Nat, 7<n →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0 := by
  apply objective48 (start:=start)
  · intro n hn hs
    by_cases h : n≤128
    · exact finite_8_128_official n hn h
    · exact rest n (by omega) hs
  · intro r
    exact ((data r).checked _ (List.all_eq_true.mp orbitCheck r (by simp))).toOrbit

/-- If the orbit window begins at most 129, there is no finite gap left to supply. -/
theorem objective_if_early {start : Nat} (hs : start≤129) (data : Fin 48 → RawOrbit)
    (orbitCheck : (List.finRange 48).all (fun r => (data r).check (start+r.val))=true) :
    ∀ n : Nat, 7<n →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0 :=
  objective_after_128 data (fun _ hn hn' => False.elim (by omega)) orbitCheck

#print axioms finite_8_128_official
#print axioms objective_after_128
#print axioms objective_if_early

end MO316208Lift
