module
prelude
public import OriginalCubicCounting
public import TerminalPhysicalMass

@[expose] public section
namespace Erdos41.OriginalCubicCounting
open Set

/-- At unbounded endpoints the exact positive physical count has one
common family of shortfall-density bounds for every rational threshold. -/
theorem terminal_mass (A : Set Nat) (B : NtupleCondition A 3) (inf : A.Infinite) (n : Nat) :
    ∃ N, n ≤ N ∧ ∀ h d, 0 < h → 0 < d → 1000000000000000*h ≤ 1544247915653983*d →
      (1544247915653983*d-1000000000000000*h)*N <
        (1544247915653983*d)*(TerminalPhysicalMass.goodTimes
          (fun T => (A ∩ Icc 1 T).ncard) N h d).ncard := by
  obtain ⟨N,late,low⟩ := elliptic_cofinal A B inf n
  have mono (i j : Nat) (le : i ≤ j) : (A ∩ Icc 1 i).ncard ≤ (A ∩ Icc 1 j).ncard := by
    apply Set.ncard_le_ncard _ ((Set.finite_Icc 1 j).subset (fun _ h => h.2))
    intro x hx
    exact ⟨hx.1,hx.2.1,Nat.le_trans hx.2.2 le⟩
  exact ⟨N,late,TerminalPhysicalMass.at_endpoint _ mono _ _ N low⟩

end Erdos41.OriginalCubicCounting
#print axioms Erdos41.OriginalCubicCounting.terminal_mass
