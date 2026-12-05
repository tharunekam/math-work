module
prelude
public import MovingSignedIndexPacking

@[expose] public section
namespace Erdos41.MovingSignedPeakBound
open CrossingHorizon SmoothStretchCrossing MovingSignedGrid MovingSignedRanges MovingSignedEnvelope
open MovingSignedIndexPacking (doublings)

theorem smooth_count (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (b t G N : Nat) (bp : 0<b) (tp : 0<t) (Gp : 0<G) (edgeN : b*2^(24*t)≤N)
    (step : ∀i,b≤i → i<N → f (i+1)≤f i+G*(i+1)^2) :
    MovingRankDoublings.goodCount (value (segment f b) b t) (2*t)≤162*G := by
  let h := segment f b
  let v := value h b t
  let xs := doublings v (2*t)
  have few := MovingSignedIndexPacking.budget h (segment_increasing f inc b) (segment_unique f inc valid b)
    b t (81*G) bp tp (Nat.mul_pos (by decide) Gp) xs (MovingSignedIndexPacking.nodup _ _) (fun _ hj => hj)
    (by
      intro j hj i _ hi
      have jt := (MovingSignedIndexPacking.mem.mp hj).1
      have within := Nat.le_trans (edge b t j tp (by omega)) edgeN
      exact at_scale f inc b (scale b t j) G N (base_le b t j) within i hi step)
  rw [show xs.length=MovingRankDoublings.goodCount v (2*t) from MovingSignedIndexPacking.length _ _] at few
  change MovingRankDoublings.goodCount v (2*t)≤162*G
  omega

/-- If every normalized gap throughout a moving interval of 24t binary
rank scales is at most G, its logarithmic length is O(G log(2+G)).
The parameters u and w can be chosen as ceiling binary logarithms. -/
theorem moving (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (b t G N u w : Nat) (bp : 0<b) (tp : 0<t) (Gp : 0<G) (edgeN : b*2^(24*t)≤N)
    (constant : 36*(32*G)≤2^u) (factor : 144*(32*G)≤2^w)
    (step : ∀i,b≤i → i<N → f (i+1)≤f i+G*(i+1)^2) :
    4*t≤u+w*(162*G) := by
  let h := segment f b
  have lower := count h (segment_increasing f inc b) (segment_unique f inc valid b) b t (32*G) u w bp constant factor
    (by
      intro j jt
      let m := scale b t j
      have bm := base_le b t j
      have fit := Nat.le_trans (edge b t j tp jt) edgeN
      have raw := from_steps f b (4*m) G N (by change b≤4*scale b t j; omega)
        (by change b+4*scale b t j≤N; omega) step
      have paid := Nat.mul_le_mul_left 8 raw
      have eq : 8*(4*G*(4*m)^3)=32*G*(4*m)^3 := by grind only
      rwa [eq] at paid)
  exact Nat.le_trans lower (Nat.add_le_add_left (Nat.mul_le_mul_left w
    (smooth_count f inc valid b t G N bp tp Gp edgeN step)) u)

theorem exists_spike (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (b t G N u w : Nat) (bp : 0<b) (tp : 0<t) (Gp : 0<G) (edgeN : b*2^(24*t)≤N)
    (constant : 36*(32*G)≤2^u) (factor : 144*(32*G)≤2^w) (wide : u+w*(162*G)<4*t) :
    ∃i,b≤i ∧ i<N ∧ f i+G*(i+1)^2<f (i+1) := by
  apply Classical.byContradiction
  intro failed
  have bound := moving f inc valid b t G N u w bp tp Gp edgeN constant factor (by
    intro i bi iN
    apply Nat.le_of_not_gt
    intro gt; exact failed ⟨i,bi,iN,gt⟩)
  omega

end Erdos41.MovingSignedPeakBound
#print axioms Erdos41.MovingSignedPeakBound.smooth_count
#print axioms Erdos41.MovingSignedPeakBound.moving
#print axioms Erdos41.MovingSignedPeakBound.exists_spike
