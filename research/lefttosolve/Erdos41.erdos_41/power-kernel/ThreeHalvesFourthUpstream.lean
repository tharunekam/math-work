module
public import ThreeHalvesFourthVerified
public import StructuralUpstream

@[expose] public section
namespace Erdos41.ThreeHalvesFourthTail

theorem bh_iff_upstream (h : ℕ) (P : ℕ → Prop) :
    Iff (RationalPowerOrder.BH h P) (NtupleCondition {n : ℕ | P n} h) := by
  constructor
  · intro H I J hI hJ hi hj hs
    induction I using Quot.inductionOn with | _ u =>
      induction J using Quot.inductionOn with | _ v =>
        exact Multiset.coe_eq_coe.mpr (H u v hI hJ hi hj hs)
  · intro H u v hu hv hlu hlv he
    exact Multiset.coe_eq_coe.mp (H (u : Multiset ℕ) (v : Multiset ℕ) hu hv hlu hlv he)

theorem condition_iff (m : ℕ) :
    Iff (NtupleCondition {n : ℕ | RationalPowerOrder.tail ThreeHalvesZero.floorValue m n} 4) (Nat.le 21 m) :=
  (bh_iff_upstream 4 _).symm.trans (b4_iff m)

end Erdos41.ThreeHalvesFourthTail
#print axioms Erdos41.ThreeHalvesFourthTail.bh_iff_upstream
#print axioms Erdos41.ThreeHalvesFourthTail.condition_iff
