module
public import ProjectionSweepMass
public section

namespace Erdos132.ProjectionSweep

/-- Positive central transfers, considered cyclically. The signed trace has
opposite endpoint permutations, so the two terms at the ends of the ordinary
linear scan are covered by its complementary gap. -/
theorem cyclic_packing (D : Nat) (d : Nat → Nat)
    (single : ∀ i, i<D → 2*d i≤D)
    (forward : ∀ i j, i<j → j<D → 0<d i → 0<d j → d i+d j≤j-i)
    (returning : ∀ i j, i<j → j<D → 0<d i → 0<d j → d i+d j≤D+i-j) :
    2*prefixMass d D≤D := by
  have scan (k : Nat) (bound : k≤D) :
      prefixMass d k=0 ∨ ∃ a b, a≤b ∧ b<k ∧ 0<d a ∧ 0<d b ∧
        2*prefixMass d k≤b-a+d a+d b := by
    induction k with
    | zero => exact Or.inl (prefixMass_zero d)
    | succ k ih =>
      have past := ih (by omega)
      by_cases hz : d k=0
      · have same : prefixMass d (k+1)=prefixMass d k := by simp [prefixMass_zero,prefixMass_succ,hz]
        rcases past with h|⟨a,b,ab,bk,pa,pb,cost⟩
        · exact Or.inl (same.trans h)
        · exact Or.inr ⟨a,b,ab,by omega,pa,pb,same.symm ▸ cost⟩
      · have pk : 0<d k := by omega
        rcases past with h|⟨a,b,ab,bk,pa,pb,cost⟩
        · refine Or.inr ⟨k,k,by omega,by omega,pk,pk,?_⟩
          simp only [prefixMass_zero,prefixMass_succ,h]
          omega
        · have sep := forward b k bk (by omega) pb pk
          refine Or.inr ⟨a,k,by omega,by omega,pa,pk,?_⟩
          simp only [prefixMass_zero,prefixMass_succ]
          omega
  rcases scan D (by omega) with no|⟨a,b,ab,bD,pa,pb,cost⟩
  · omega
  · by_cases eq : a=b
    · subst b
      have only := single a bD
      omega
    · have arc := returning a b (by omega) bD pa pb
      omega

end Erdos132.ProjectionSweep

#print axioms Erdos132.ProjectionSweep.cyclic_packing
