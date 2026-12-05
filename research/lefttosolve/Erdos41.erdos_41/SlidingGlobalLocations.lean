module
prelude
public import SlidingLocationPacking
public import SlidingRankList
public import CubicGapCharge

@[expose] public section
namespace Erdos41.SlidingGlobalLocations
open CrossingBoxes CrossingHorizon WideDyadicHarmonic SlidingStretchLocal SlidingLocationPacking SlidingRankList
open CubicDeletionBox (pick pick_mem pick_nodup)

/-- A bound uniform in the window length and independent of the queried
rank range, for pairwise disjoint windows containing few large gaps. -/
theorem disjoint (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K p m : Nat) (large : 4096*d*(p+1)≤m)
    (bs : List Nat) (nd : bs.Nodup) (apart : ∀b∈bs,∀c∈bs,b≠c → b+m≤c ∨ c+m≤b)
    (few : ∀b∈bs,(ranks f K m b).length≤p) : bs.length≤524288*d*(p+1)*(K+1) := by
  let loc : Nat → Site := fun b => ((m,1),b)
  let ss := bs.map loc
  have pp := Nat.succ_pos p
  have need : 256*(p+1)*1≤m := by
    have z : 256≤4096*d := Nat.le_trans (by decide : 256≤4096) (Nat.le_mul_of_pos_right _ dp)
    simpa only [Nat.mul_one] using Nat.le_trans (Nat.mul_le_mul_right (p+1) z) large
  have mp : 0<m := by omega
  have distinct : ss.Nodup := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp _ nd
    intro a b diff eq
    exact diff (congrArg (fun z : Site => z.2) eq)
  have sep : separatedSites d (p+1) ss := by
    intro s hs u hu ne i j _ _ lo hi _ _ lo' hi'
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    have diff : b≠c := fun eq => ne (eq ▸ rfl)
    have cases_ := apart b hb c hc diff
    change b≤j at lo; change j<b+m at hi; change c≤j at lo'; change j<c+m at hi'
    omega
  have result := budget (K:=K) (X:=m*m) f inc valid dp pp (Nat.mul_pos mp mp) cap ss distinct sep
    (by
      intro s hs
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
      exact ⟨large,need,Nat.mul_one _⟩)
    (by
      intro s hs
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
      have h := few b hb
      rw [(complete f K m b).2.1] at h
      exact Nat.lt_succ_of_le h)
  simpa only [ss,List.length_map] using result

private theorem residue_gap (m b c : Nat) (same : b%m=c%m) (lt : b<c) : b+m≤c := by
  have a := Nat.mod_add_div b m
  have z := Nat.mod_add_div c m
  have le : b/m<c/m := by
    apply Classical.byContradiction
    intro wrong
    have charge := Nat.mul_le_mul_left m (show c/m≤b/m by omega)
    omega
  have pay := Nat.mul_le_mul_left m le
  rw [Nat.mul_succ] at pay
  omega

/-- Across all finite sets of starting positions, at most C·m length-m
windows contain at most p large gaps. Grouping starts by their residues
modulo m gives disjoint windows in each group. -/
theorem all_origins (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (K p m : Nat) (large : 4096*d*(p+1)≤m)
    (bs : List Nat) (nd : bs.Nodup) (few : ∀b∈bs,(ranks f K m b).length≤p) :
    bs.length≤m*(524288*d*(p+1)*(K+1)) := by
  let C := 524288*d*(p+1)*(K+1)
  let ys := fun r => pick (fun b => b%m=r) bs
  have mp : 0<m := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) dp) (Nat.succ_pos p)) large
  have byClass (r : Nat) : (ys r).length≤C := by
    apply disjoint f inc valid dp cap K p m large _ (pick_nodup _ nd)
    · intro b hb c hc diff
      have eq := (pick_mem.mp hb).2.trans (pick_mem.mp hc).2.symm
      by_cases ord : b<c
      · exact Or.inl (residue_gap m b c eq ord)
      · exact Or.inr (residue_gap m c b eq.symm (by omega))
    · intro b hb; exact few b (pick_mem.mp hb).1
  let dst := family (List.range m) ys
  have put := CubicDeletionCode.injection bs dst (fun b => (b%m,b)) nd
    (fun b hb => mem_family.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ mp),pick_mem.mpr ⟨hb,rfl⟩⟩)
    (fun _ _ _ _ eq => congrArg Prod.snd eq)
  have bound := CubicGapCharge.measure_cap (List.range m) (fun r => (ys r).length) C (fun r _ => byClass r)
  rw [List.length_range] at bound
  change bs.length≤(family (List.range m) ys).length at put
  rw [family_measure] at put
  exact Nat.le_trans put bound

end Erdos41.SlidingGlobalLocations
#print axioms Erdos41.SlidingGlobalLocations.disjoint
#print axioms Erdos41.SlidingGlobalLocations.all_origins
