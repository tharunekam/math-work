import GraphOrderConstruction
import TruncatedOrdersMathlib
import Mathlib.Data.Nat.Prime.Infinite

/-! Exact regularity at every order of a scheduled band, along an unbounded sequence of degrees. -/
namespace Ramsey552.PrimeBandGraphs
open SimpleGraph Ramsey552.GraphOrderConstruction

/-- For each c at least two, arbitrarily large even degrees occur throughout their entire square band. -/
theorem throughout (c K : Nat) (offset : 2≤c) :
    ∃ k, K≤k ∧ k%2=0 ∧ ∀ n, (k+c+1)^2≤n → n<(k+c+3)^2 →
        ∃ H : SimpleGraph (Fin n), ¬(cycleGraph 4).IsContained H ∧
        ∀ [DecidableRel H.Adj] (v : Fin n), H.degree v=k := by
  let g := PrimeBandArithmetic.gap c
  have odd_g : g%2=1 := by dsimp [g,PrimeBandArithmetic.gap];omega
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (K+g+3)
  have odd_p : p%2=1 := prime.eq_two_or_odd.resolve_left (by omega)
  let k := p-g
  have eq : p=k+PrimeBandArithmetic.gap c := by change p=p-g+g;omega
  have even : k%2=0 := by dsimp [k];omega
  have two : 2≤k := by dsimp [k];omega
  have ⟨base,ceiling⟩ := PartialOrderBounds.square_band offset eq
  refine ⟨k,by dsimp [k];omega,even,?_⟩
  intro n lo hi
  exact realize (TruncatedOrders.realizes two even (TruncatedOrders.native_prime prime)
    (Nat.le_trans base lo) (Nat.le_trans (Nat.le_of_lt hi) ceiling))

#print axioms throughout
end Ramsey552.PrimeBandGraphs
