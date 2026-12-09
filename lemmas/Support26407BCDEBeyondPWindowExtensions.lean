prelude
import Support26407BCDEBeyondPWindowPowers

namespace Support26407BCDEBeyondPWindowExtensions
open Support26407BCDEBeyondPWindow Support26407BCDEBeyondPWindowPowers
open Repeated41TailEulerOvershoot Support26407PredecessorForcing

/-- Every genuine support containing the given finite set has an additional
member if the finite set itself fails the exact balance. -/
private theorem extra {V K : List Nat} {a b seed : Nat}
    (h : Support V (2^a) (41^b) seed) (inc : K ⊆ V) (nd : K.Nodup)
    (bad : (2^a+1)*(41^b+1)*numerator K ≠ 2*2^a*41^b*K.prod) :
    ∃ p ∈ V, p ∉ K := by
  apply Classical.byContradiction
  intro none
  have eq : V.Perm K := (List.perm_ext_iff_of_nodup h.distinct nd).mpr (fun p =>
    ⟨fun hp => Classical.byContradiction (fun hn => none ⟨p,hp,hn⟩), fun hp => inc hp⟩)
  have num : numerator V = numerator K := (eq.map (·+1)).prod_nat
  have balance : (2^a+1)*(41^b+1)*numerator V = 2*2^a*41^b*V.prod := h.balance
  rw [num, eq.prod_nat] at balance
  exact bad balance

theorem extendsA {V : List Nat} {a b seed : Nat} (h : Support V (2^a) (41^b) seed)
    (contains : setA ⊆ V) : ∃ p ∈ V, p ∉ setA :=
  extra h contains branchA.1 (impossibleA a b)

theorem extendsB {V : List Nat} {a b seed : Nat} (h : Support V (2^a) (41^b) seed)
    (contains : setB ⊆ V) : ∃ p ∈ V, p ∉ setB :=
  extra h contains branchB.1 (impossibleB a b)

#print axioms extendsA
#print axioms extendsB
end Support26407BCDEBeyondPWindowExtensions
