module
prelude
public import GlobalRankUpper
public import GlobalRank9Tree

@[expose] public section
namespace Erdos41.GlobalRank9
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536

abbrev row : List Nat := GlobalRankUpper.row9

theorem attained : GlobalCubicCertificate.Attains row 9 278 729 8 :=
  GlobalRankUpper.attained9

theorem refuted : FrontierCachedSearch.run 277 (fun i => (278*i^3-1)/729) 8 1 [0]=true := by
  exact GlobalRank9Certificate.part_0

/-- Sharp global minimax at rank 9, including every unprescribed first entry. -/
theorem sharp :
    (∀ f : Fin 9 → Nat, (∀i j, i<j → f i<f j) →
      PrefixTransplant.B3 (fun x => ∃i, f i=x) → ∃i, 278*(i.val+1)^3≤729*f i) ∧
    GlobalCubicCertificate.Attains row 9 278 729 8 :=
  ⟨GlobalCubicCertificate.lower 278 729 8 _ (by decide) refuted,attained⟩

end Erdos41.GlobalRank9
#print axioms Erdos41.GlobalRank9.sharp
