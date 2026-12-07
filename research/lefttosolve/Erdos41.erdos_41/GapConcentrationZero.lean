module
prelude
public import AllGapWindows
public import GapCubicSeparation
public import CofinalZeroRatio

@[expose] public section
namespace Erdos41.GapConcentrationZero

/-- Count the true positive gaps in a physical interval of prescribed length. -/
noncomputable def gaps (A : Set Nat) (K H : Nat) : Nat :=
  (UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K+H)).ncard

/-- Every translated gap count is controlled by the actual positive-site count at its own scale. -/
theorem product (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (H K : Nat) :
    ((A ∩ Set.Icc 1 H).ncard-1)*gaps A K H ≤ 2*(H+H+1) := by
  classical
  let T := (Finset.Icc 1 H).filter fun x => x∈A
  have anchors : ∀ x ∈ T, x∈A ∧ 0≤x ∧ x≤0+H := by
    intro x hx
    obtain ⟨interval,original⟩ := Finset.mem_filter.mp hx
    exact ⟨original,Nat.zero_le _,by simpa only [Nat.zero_add] using (Finset.mem_Icc.mp interval).2⟩
  have p := AllGapWindows.translated A B T 0 H K H anchors
  have tags : (if 0+H≤K then 1 else 2) ≤ 2 := by split <;> decide
  have width : (SharpGapPalette.available A (0+K) (0+K+H+H)).card ≤ H+H+1 := by
    apply (Finset.card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  have out := p.trans (Nat.mul_le_mul tags width)
  have eq : (T:Set Nat)=A ∩ Set.Icc 1 H := by
    ext x
    constructor
    · intro mem
      obtain ⟨interval,original⟩ := Finset.mem_filter.mp mem
      exact ⟨original,Finset.mem_Icc.mp interval⟩
    · intro mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr mem.2,mem.1⟩
  rw [←eq,Set.ncard_coe_finset]
  exact out

/-- Unbounded normalized concentration of the actual gap set forces arbitrarily expensive
positive-site counts at cofinal physical lengths. -/
theorem counts (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (rich : ∀ C n : Nat, ∃ H, n≤H ∧ ∃ K, C*H^2 < (gaps A K H)^3) :
    ∀ p n : Nat, ∃ H, n≤H ∧ p*(A∩Set.Icc 1 H).ncard^3 < H := by
  intro p n
  obtain ⟨H,large,K,many⟩ := rich (1728*p) (max n (p+1))
  have lt : p<H := by omega
  exact ⟨H,by omega,GapCubicSeparation.small _ _ H p lt (product A B H K) many⟩

/-- The original real zero liminf under unbounded two-thirds-scale concentration in translated
windows of the actual positive difference set. -/
theorem zero (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (rich : ∀ C n : Nat, ∃ H, n≤H ∧ ∃ K, C*H^2 < (gaps A K H)^3) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  CofinalZeroRatio.zero _ (fun p _ n => counts A B rich p n)

end Erdos41.GapConcentrationZero
#print axioms Erdos41.GapConcentrationZero.product
#print axioms Erdos41.GapConcentrationZero.counts
#print axioms Erdos41.GapConcentrationZero.zero
