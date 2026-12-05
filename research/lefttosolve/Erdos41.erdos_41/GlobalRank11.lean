module
prelude
public import GlobalCubicCertificate
public import GlobalRank11Tree

@[expose] public section
namespace Erdos41.GlobalRank11
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536

def row : List Nat := [0,1,7,29,38,55,144,238,311,451,607]

theorem attained : GlobalCubicCertificate.Attains row 11 119 256 7 := by
  exact ⟨by decide,by decide,SortedTripleMask.b3_of_pass row (by decide +kernel),
    by decide,by decide,by decide⟩

theorem refuted : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 10 1 [0]=true := by
  exact GlobalRank11Certificate.part_0

/-- Sharp global minimax at rank 11, including every unprescribed first entry. -/
theorem sharp :
    (∀ f : Fin 11 → Nat, (∀i j, i<j → f i<f j) →
      PrefixTransplant.B3 (fun x => ∃i, f i=x) → ∃i, 119*(i.val+1)^3≤256*f i) ∧
    GlobalCubicCertificate.Attains row 11 119 256 7 :=
  ⟨GlobalCubicCertificate.lower 119 256 10 _ (by decide) refuted,attained⟩

end Erdos41.GlobalRank11
#print axioms Erdos41.GlobalRank11.sharp
