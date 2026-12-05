module
prelude
public import MovingSignedPeakBound

@[expose] public section
namespace Erdos41.MovingSignedPeakFrequency
open CrossingHorizon SmoothStretchCrossing MovingSignedGrid MovingSignedRanges MovingSignedEnvelope
open MovingSignedIndexPacking (doublings)
open CubicDeletionBox (pick pick_mem pick_nodup)

private theorem split (Q : Nat → Prop) (xs : List Nat) :
    (pick Q xs).length+(pick (fun j => ¬Q j) xs).length=xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases hj : Q j
    · simp only [pick,List.filter_cons,decide_eq_true hj,decide_eq_false (not_not_intro hj),if_true,if_false,List.length_cons] at *
      omega
    · simp only [pick,List.filter_cons,decide_eq_false hj,decide_eq_true hj,if_true,if_false,List.length_cons] at *
      omega

/-- For a cubic deadline a positive proportion of all nearby scales have
a normalized gap on the scale of the logarithmic width. The exact linear
choice for G is specified by the permitted right-hand side. -/
theorem many (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (d b t G u w : Nat) (cap : ∀i,f i≤(d*(i+1))^3) (bp : 0<b) (tp : 0<t) (Gp : 0<G)
    (constant : 36*(216*d^3)≤2^u) (factor : 144*(216*d^3)≤2^w) :
    ∃js,js.Nodup ∧ js⊆List.range (2*t) ∧ 4*t≤u+w*(162*G+js.length) ∧
      ∀j∈js,∃i,b+2*scale b t j≤i ∧ i<b+8*scale b t j ∧ f i+G*(i+1)^2<f (i+1) := by
  classical
  let h := segment f b
  let v := value h b t
  let X := doublings v (2*t)
  let P := fun j => ∃i,b+2*scale b t j≤i ∧ i<b+8*scale b t j ∧ f i+G*(i+1)^2<f (i+1)
  let js := pick P X
  let quiet := pick (fun j => ¬P j) X
  have count_ := count h (segment_increasing f inc b) (segment_unique f inc valid b) b t (216*d^3) u w bp constant factor
    (by
      intro j _
      let s := scale b t j
      have bs := base_le b t j
      have raw := from_cap f d cap b (4*s) bp (by change b≤4*scale b t j; omega)
      have paid := Nat.mul_le_mul_left 8 raw
      have eq : 8*(27*d^3*(4*s)^3)=216*d^3*(4*s)^3 := by grind only
      rwa [eq] at paid)
  have few := MovingSignedIndexPacking.budget h (segment_increasing f inc b) (segment_unique f inc valid b)
    b t (81*G) bp tp (Nat.mul_pos (by decide) Gp) quiet (pick_nodup _ (MovingSignedIndexPacking.nodup _ _))
    (fun j hj => (pick_mem.mp hj).1) (by
      intro j hj i lo hi
      have bad := (pick_mem.mp hj).2
      let s := scale b t j
      have step : f (b+i+1)≤f (b+i)+G*(b+i+1)^2 := by
        apply Nat.le_of_not_gt; intro large
        exact bad ⟨b+i,by omega,by omega,large⟩
      have bs := base_le b t j
      have hsq := Nat.mul_le_mul_left G (Nat.pow_le_pow_left (show b+i+1≤9*s by change _≤9*scale b t j; omega) 2)
      have eq : G*(9*s)^2=(81*G)*(s*s) := by grind only
      rw [eq] at hsq
      have ord := mono inc (i:=b) (j:=b+i) (by omega)
      change f (b+(i+1))-f b≤f (b+i)-f b+(81*G)*(s*s)
      rw [←Nat.add_assoc]; omega)
  have parts := split P X
  change js.length+quiet.length=X.length at parts
  rw [show X.length=MovingRankDoublings.goodCount v (2*t) from MovingSignedIndexPacking.length _ _] at parts
  have lim : MovingRankDoublings.goodCount v (2*t)≤162*G+js.length := by omega
  refine ⟨js,pick_nodup _ (MovingSignedIndexPacking.nodup _ _),?_,Nat.le_trans count_
    (Nat.add_le_add_left (Nat.mul_le_mul_left w lim) u),fun _ hj => (pick_mem.mp hj).2⟩
  intro j hj
  exact List.mem_range.mpr (MovingSignedIndexPacking.mem.mp (pick_mem.mp hj).1).1

end Erdos41.MovingSignedPeakFrequency
#print axioms Erdos41.MovingSignedPeakFrequency.many
