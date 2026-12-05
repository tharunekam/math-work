module
prelude
public import GlobalCubicCertificate
public import GlobalRank10Tree

@[expose] public section
namespace Erdos41.GlobalRank10
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536

def row : List Nat := [0,2,5,14,34,47,143,215,303,406]

theorem attained : GlobalCubicCertificate.Attains row 10 215 512 7 := by
  exact ⟨by decide,by decide,SortedTripleMask.b3_of_pass row (by decide +kernel),
    by decide,by decide,by decide⟩

theorem refuted : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 9 1 [0]=true := by
  exact GlobalRank10Certificate.part_0

/-- Sharp global minimax at rank 10, including every unprescribed first entry. -/
theorem sharp :
    (∀ f : Fin 10 → Nat, (∀i j, i<j → f i<f j) →
      PrefixTransplant.B3 (fun x => ∃i, f i=x) → ∃i, 215*(i.val+1)^3≤512*f i) ∧
    GlobalCubicCertificate.Attains row 10 215 512 7 :=
  ⟨GlobalCubicCertificate.lower 215 512 9 _ (by decide) refuted,attained⟩

end Erdos41.GlobalRank10
#print axioms Erdos41.GlobalRank10.sharp
