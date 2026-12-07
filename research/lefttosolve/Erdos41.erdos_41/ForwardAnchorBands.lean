module
prelude
public import FewSiteGaps
public import GapConcentrationZero
public import ForwardBandScalars

@[expose] public section
namespace Erdos41.ForwardAnchorBands
open FullForwardGapCount GapConcentrationZero

noncomputable def sites (A : Set Nat) (H : Nat) : Finset Nat := by
  classical
  exact (Finset.Icc 1 H).filter fun x => x∈A

theorem member (A : Set Nat) (H x : Nat) : x∈sites A H ↔ x∈A ∧ 1≤x ∧ x≤H := by
  classical
  simp only [sites,Finset.mem_filter,Finset.mem_Icc]
  tauto

theorem card (A : Set Nat) (H : Nat) : (sites A H).card=(A∩Set.Icc 1 H).ncard := by
  have eq : (sites A H : Set Nat)=A∩Set.Icc 1 H := by
    ext x
    exact member A H x
  rw [←eq,Set.ncard_coe_finset]

theorem upper (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (t : Nat) (pos : 0<t) :
    (sites A (t^3)).card≤5*t := by
  let H := t^3
  have pairs := FewSiteGaps.pairs A B H
  rw [Nat.choose_two_right] at pairs
  have cap := product A B H 0
  have equal : gaps A 0 H=cumulative A H := by
    unfold gaps cumulative
    congr 1
    ext d
    constructor
    · rintro ⟨gap,_,hi⟩
      exact ⟨gap,gap.1,by simpa only [Nat.zero_add] using hi⟩
    · rintro ⟨gap,_,hi⟩
      exact ⟨gap,Nat.zero_le _,by simpa only [Nat.zero_add] using hi⟩
  rw [equal] at cap
  rw [card]
  exact ForwardBandScalars.upper _ _ t pos pairs cap

noncomputable def band (A : Set Nat) (s t : Nat) : Finset Nat := by
  classical
  exact sites A (t^3) \ sites A (s^3)

theorem band_member (A : Set Nat) (s t x : Nat) :
    x∈band A s t ↔ x∈A ∧ s^3<x ∧ x≤t^3 := by
  classical
  simp only [band,Finset.mem_sdiff,member]
  constructor
  · rintro ⟨⟨ax,one,hi⟩,notLow⟩
    exact ⟨ax,by by_contra! low; exact notLow ⟨ax,one,low⟩,hi⟩
  · rintro ⟨ax,lo,hi⟩
    exact ⟨⟨ax,by omega,hi⟩,fun mem => (Nat.not_lt_of_ge mem.2.2) lo⟩

theorem enough (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (p t : Nat) (pos : 0<t)
    (lower : ((8*(p+1))*t)^3 ≤ p*(A∩Set.Icc 1 (((8*(p+1))*t)^3)).ncard^3) :
    t≤(band A t ((8*(p+1))*t)).card := by
  classical
  have inc : t≤(8*(p+1))*t := by
    have h := Nat.mul_le_mul_right t (show 1 ≤ 8*(p+1) by omega)
    simpa only [Nat.one_mul] using h
  have s : sites A (t^3) ⊆ sites A (((8*(p+1))*t)^3) := by
    intro x mem
    obtain ⟨ax,lo,hi⟩ := (member _ _ _).mp mem
    exact (member _ _ _).mpr ⟨ax,lo,hi.trans (Nat.pow_le_pow_left inc 3)⟩
  rw [←card] at lower
  simpa only [band,Finset.card_sdiff_of_subset s] using
    ForwardBandScalars.band _ _ t p (upper A B t pos) lower

end Erdos41.ForwardAnchorBands
#print axioms Erdos41.ForwardAnchorBands.upper
#print axioms Erdos41.ForwardAnchorBands.enough
