module
prelude
public import SharpGapPalette

@[expose] public section
namespace Erdos41.AllGapWindows

/-- The sharp inequality directly counts all genuine positive gaps in a translated interval. -/
theorem translated (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T : Finset Nat) (L h K H : Nat) (anchors : ∀ x ∈ T, x ∈ A ∧ L≤x ∧ x≤L+h) :
    (T.card-1)*(UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K+H)).ncard ≤
      (if L+h≤K then 1 else 2) * (SharpGapPalette.available A (L+K) (L+K+h+H)).card := by
  classical
  let G := (Finset.Icc K (K+H)).filter (fun d => d ∈ UnfoldedGapBanach.positiveGaps A)
  have edge (d : Nat) (hd : d ∈ G) : ∃ z ∈ A, z + d ∈ A :=
    (Finset.mem_filter.mp hd).2.2
  let z (d : Nat) := if hd : d ∈ G then (edge d hd).choose else 0
  have zs (d : Nat) (hd : d ∈ G) : z d ∈ A ∧ z d + d ∈ A := by
    simpa only [z,dif_pos hd] using (edge d hd).choose_spec
  have fin := SharpGapPalette.holes A B T G L h K H z anchors (by
    intro d hd
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    exact ⟨hg.1,hlo,hhi,zs d hd⟩)
  have eq : (G : Set Nat) = UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K+H) := by
    ext d
    simp [G, and_comm]
  rwa [←eq,Set.ncard_coe_finset]

end Erdos41.AllGapWindows
#print axioms Erdos41.AllGapWindows.translated
