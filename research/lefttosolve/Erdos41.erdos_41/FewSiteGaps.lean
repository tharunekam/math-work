module
prelude
public import FullForwardGapCount
public import GapTranslateFibres

@[expose] public section
namespace Erdos41.FewSiteGaps

/-- Every increasing pair of sites below H contributes its own positive difference. -/
theorem pairs (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (H : Nat) :
    ((A ∩ Set.Icc 1 H).ncard).choose 2 ≤ FullForwardGapCount.cumulative A H := by
  classical
  let T := (Finset.Icc 1 H).filter fun x => x∈A
  let G := (Finset.Icc 1 H).filter fun d => d∈UnfoldedGapBanach.positiveGaps A
  let S := (T ×ˢ T).filter fun p => p.1<p.2
  let F (p : Nat × Nat) := p.2-p.1
  have data {x y : Nat} (mem : (x,y) ∈ S) : x∈A ∧ y∈A ∧ x<y ∧ y≤H := by
    obtain ⟨pair,lt⟩ := Finset.mem_filter.mp mem
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp pair
    exact ⟨(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2,lt,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2⟩
  have maps : Set.MapsTo F S G := by
    rintro ⟨x,y⟩ mem
    obtain ⟨xa,ya,lt,hi⟩ := data mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by change 1≤y-x; omega,by change y-x≤H; omega⟩,?_⟩
    exact ⟨by change 0<y-x; omega,x,xa,by simpa only [F,Nat.add_sub_of_le lt.le] using ya⟩
  have inj : Set.InjOn F S := by
    rintro ⟨x,y⟩ first ⟨u,v⟩ second eq
    obtain ⟨xa,ya,lt,_⟩ := data first
    obtain ⟨ua,va,uv,_⟩ := data second
    change y-x=v-u at eq
    let d := y-x
    have yd : x+d=y := by dsimp [d]; omega
    have vd : u+d=v := by dsimp [d]; omega
    have same := (GapTranslateFibres.hits (UnfoldedMixedShellCharge.unique A B)
      ua xa (yd ▸ ya) (by change 0<y-x; omega)).mp (vd ▸ va)
    exact Prod.ext same.symm (by omega)
  have size := Finset.card_le_card_of_injOn F maps inj
  change ((T ×ˢ T).filter (fun p => p.1<p.2)).card ≤ G.card at size
  rw [Finset.card_product_filter_lt] at size
  have src : (T : Set Nat)=A ∩ Set.Icc 1 H := by
    ext x
    constructor
    · intro mem
      obtain ⟨i,s⟩ := Finset.mem_filter.mp mem
      exact ⟨s,Finset.mem_Icc.mp i⟩
    · intro mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr mem.2,mem.1⟩
  have dst : (G : Set Nat)=UnfoldedGapBanach.positiveGaps A ∩ Set.Icc 1 H := by
    ext x
    constructor
    · intro mem
      obtain ⟨i,s⟩ := Finset.mem_filter.mp mem
      exact ⟨s,Finset.mem_Icc.mp i⟩
    · intro mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr mem.2,mem.1⟩
  change ((A ∩ Set.Icc 1 H).ncard).choose 2 ≤
    (UnfoldedGapBanach.positiveGaps A ∩ Set.Icc 1 H).ncard
  rwa [←src,←dst,Set.ncard_coe_finset,Set.ncard_coe_finset]

end Erdos41.FewSiteGaps
#print axioms Erdos41.FewSiteGaps.pairs
