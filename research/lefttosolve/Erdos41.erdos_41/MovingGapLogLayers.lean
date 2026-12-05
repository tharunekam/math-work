module
prelude
public import CubicMovingGapRate
public import StretchSums

@[expose] public section
namespace Erdos41.MovingGapLogLayers
open CrossingHorizon WideDyadicHarmonic CubicGapCharge CubicGapPartition MovingRankTransfer CubicMovingGapRate

/-- A layer of logarithmic width q, charged at the additional reciprocal
price 1/q. Consecutive layer widths q,2q,4q,… have adjacent rank endpoints. -/
def layer (f : Nat → Nat) (q T : Nat) :=
  measure (selected (2^q) (2^q*2^q) (cutoff q) f) (weight f (T/q))

theorem scale (f : Nat → Nat) (q T c : Nat) : c*layer f q T≤layer f q (c*T) := by
  apply CubicGapMoment.measure_mul_le
  intro j _
  let g := gap f j
  let r := (rank j)^3
  have h := Nat.mul_div_le_mul_div_assoc c (486*(T/q)*g) r
  have pay := Nat.mul_div_le_mul_div_assoc c T q
  have left : c*(486*(T/q)*g)=486*(c*(T/q))*g := by ac_rfl
  rw [left] at h
  exact Nat.le_trans h (Nat.div_le_div_right (Nat.mul_le_mul_right g (Nat.mul_le_mul_left 486 pay)))

theorem one (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (q : Nat) (late : 131072^3≤q) : ∃T,0<T ∧ T≤6612480*layer f q T := by
  have qp : 0<q := by omega
  obtain ⟨S,sp,lower⟩ := first f inc valid q (2^q) (2^q*2^q) late (Nat.pow_pos (by decide)) (Nat.le_refl _)
  refine ⟨q*S,Nat.mul_pos qp sp,?_⟩
  change q*S≤6612480*measure _ (weight f ((q*S)/q))
  simpa only [Nat.mul_div_cancel_left _ qp] using lower

private theorem common (f : Nat → Nat) (qs : List Nat)
    (available : ∀q∈qs,∃T,0<T ∧ T≤6612480*layer f q T) :
    ∃T,0<T ∧ ∀q∈qs,T≤6612480*layer f q T := by
  induction qs with
  | nil => exact ⟨1,by decide,fun _ h => (List.not_mem_nil h).elim⟩
  | cons q qs ih =>
    obtain ⟨S,sp,first_⟩ := available q List.mem_cons_self
    obtain ⟨R,rp,others⟩ := ih (fun a ha => available a (List.mem_cons_of_mem _ ha))
    have lift_ (q x c : Nat) (h : x≤6612480*layer f q x) : c*x≤6612480*layer f q (c*x) := by
      have paid := Nat.mul_le_mul_left c h
      have eq : c*(6612480*layer f q x)=6612480*(c*layer f q x) := by ac_rfl
      rw [eq] at paid
      exact Nat.le_trans paid (Nat.mul_le_mul_left 6612480 (scale f q x c))
    refine ⟨R*S,Nat.mul_pos rp sp,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact lift_ a S R first_
    · simpa only [Nat.mul_comm S R] using lift_ a R S (others a tail)

private theorem constant (qs : List Nat) (T : Nat) : measure qs (fun _ => T)=qs.length*T := by
  induction qs with
  | nil => simp [WideDyadicHarmonic.measure]
  | cons q qs ih =>
    change T+measure qs (fun _ => T)=(qs.length+1)*T
    rw [ih,Nat.succ_mul,Nat.add_comm]

/-- Uniform linear growth in the number of logarithmic layers of the
first-moment gap sum with the critical extra logarithmic denominator.
The cutoff for individual gaps increases with their absolute rank. -/
theorem divergence (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (Q n : Nat) (late : 131072^3≤Q) :
    ∃T,0<T ∧ n*T≤6612480*measure (List.range n) (fun j => layer f (Q*2^j) T) := by
  let qs := (List.range n).map (fun j => Q*2^j)
  obtain ⟨T,tp,at_⟩ := common f qs (by
    intro q hq; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    exact one f inc valid _ (Nat.le_trans late (Nat.le_mul_of_pos_right Q (Nat.pow_pos (by decide)))))
  have total := StretchSums.mono qs (fun _ => T) (fun q => 6612480*layer f q T) at_
  rw [constant,measure_mul] at total
  refine ⟨T,tp,?_⟩
  simpa only [qs,List.length_map,List.length_range,StretchSums.map] using total

end Erdos41.MovingGapLogLayers
#print axioms Erdos41.MovingGapLogLayers.scale
#print axioms Erdos41.MovingGapLogLayers.one
#print axioms Erdos41.MovingGapLogLayers.divergence
