prelude
import Support26407BCDEBeyondPWindowIntegers

namespace Support26407BCDEBeyondPWindowIntegerExtensions
open Support26407BCDEBeyondPWindow Support26407BCDEBeyondPWindowIntegers
open Repeated41TailEulerOvershoot Support26407PredecessorForcing

/-- Every genuine support containing the given finite set has an additional
member if the finite set itself fails the exact balance. -/
private theorem extra {V K : List Nat} {u v seed : Nat}
    (h : Support V u v seed) (inc : K ⊆ V) (nd : K.Nodup)
    (bad : (u+1)*(v+1)*numerator K ≠ 2*u*v*K.prod) :
    ∃ p ∈ V, p ∉ K := by
  apply Classical.byContradiction
  intro none
  have eq : V.Perm K := (List.perm_ext_iff_of_nodup h.distinct nd).mpr (fun p =>
    ⟨fun hp => Classical.byContradiction (fun hn => none ⟨p,hp,hn⟩), fun hp => inc hp⟩)
  have num : numerator V = numerator K := (eq.map (·+1)).prod_nat
  have balance : (u+1)*(v+1)*numerator V = 2*u*v*V.prod := h.balance
  rw [num, eq.prod_nat] at balance
  exact bad balance

theorem extendsA {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (contains : setA ⊆ V) : ∃ p ∈ V, p ∉ setA :=
  extra h contains branchA.1 (reject checkedA (Nat.lt_of_lt_of_le (by decide +kernel) h.binaryFloor)
    (Nat.lt_of_lt_of_le (by decide +kernel) h.otherFloor))

theorem extendsB {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (contains : setB ⊆ V) : ∃ p ∈ V, p ∉ setB :=
  extra h contains branchB.1 (reject checkedB (Nat.lt_of_lt_of_le (by decide +kernel) h.binaryFloor)
    (Nat.lt_of_lt_of_le (by decide +kernel) h.otherFloor))

#print axioms extendsA
#print axioms extendsB
end Support26407BCDEBeyondPWindowIntegerExtensions
