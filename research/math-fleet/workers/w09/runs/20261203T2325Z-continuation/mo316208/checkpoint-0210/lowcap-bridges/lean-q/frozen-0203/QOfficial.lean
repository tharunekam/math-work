import QObjective
import FiniteAssembly

namespace MO316208Lift.Q

/-- The complete Q reduction with the original official adjacent-sum definition. -/
theorem objective_after_128 {start : Nat} (data : Fin 48 → RawOrbit)
    (rest : ∀ n : Nat, 129≤n → n<start →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0)
    (orbitCheck : (List.finRange 48).all (fun r => checkOrbit (start+r.val) (data r))=true) :
    ∀ n : Nat, 7<n →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0 := by
  apply checked_all data _ orbitCheck
  intro n hn hs
  by_cases h : n≤128
  · exact MO316208Lift.finite_8_128_official n hn h
  · exact rest n (by omega) hs

/-- Q phases 18 through 25 and packet indices m=2 through 7 cover this exact base window. -/
theorem window_sizes (C : Nat) (r : Fin 48) :
    C+34+r.val=(18+r.val%8)+C+8*(2+r.val/8) := by omega

theorem window_bounds (C : Nat) (hC : 26≤C) (r : Fin 48) :
    3≤(18+r.val%8:Int) ∧ 18≤1-(18+r.val%8:Int)+(C+34+r.val:Nat) := by omega

/-- At C≤95 the existing unconditional prefix leaves no gap before the Q orbit window. -/
theorem objective_if_C_le_95 {C : Nat} (hC : C≤95) (data : Fin 48 → RawOrbit)
    (orbitCheck : (List.finRange 48).all (fun r => checkOrbit (C+34+r.val) (data r))=true) :
    ∀ n : Nat, 7<n →
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs=0 :=
  objective_after_128 data (fun _ hn hn' => False.elim (by omega)) orbitCheck

#print axioms objective_after_128
#print axioms window_sizes
#print axioms window_bounds
#print axioms objective_if_C_le_95

end MO316208Lift.Q
