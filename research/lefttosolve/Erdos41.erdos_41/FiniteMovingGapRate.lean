module
prelude
public import FiniteRowReflection
public import CubicMovingGapRate

@[expose] public section
namespace Erdos41.FiniteMovingGapRate
open CrossingHorizon FiniteRowCompletion CubicGapCharge CubicGapPartition WideDyadicHarmonic MovingRankTransfer CubicMovingGapRate

theorem transfer (f g : Nat → Nat) (m N K T : Nat) (same : ∀i,i≤N → f i=g i) :
    measure (selected m N K f) (weight f T)≤measure (selected m N K g) (weight g T) := by
  have gap_eq (j : Nat) (lt : j<N) : gap f j=gap g j := by
    dsimp only [gap]
    rw [same (j+1) (by omega),same j (by omega)]
  apply weighted _ _ id _ _ (CubicDeletionBox.pick_nodup _ List.nodup_range)
  · intro j hj
    obtain ⟨lo,lt,big⟩ := selected_mem.mp hj
    rw [gap_eq j lt] at big
    exact selected_mem.mpr ⟨lo,lt,big⟩
  · intro a _ b _ same_; exact same_
  · intro j hj; dsimp only [weight,id_eq]; rw [gap_eq j (selected_mem.mp hj).2.1]

/-- The moving first-moment estimate requires only the finite B₃ property
and the indicated finite rank interval; the rest of f is arbitrary. -/
theorem finite (f : Nat → Nat) (L : Nat) (ord : ∀i,i<L → f i<f (i+1)) (valid : ListTripleBridge.Unique (prefix f L))
    (q m N : Nat) (late : 131072^3≤q) (mp : 0<m) (inside : m*2^q≤N) (end_ : N≤L) :
    ∃T,0<T ∧ q*T≤6612480*measure (selected m N (cutoff q) f) (weight f T) := by
  let h := complete f L
  obtain ⟨T,tp,lower⟩ := first h (increasing f L ord) (FiniteRowCompletion.unique f L ord valid) q m N late mp inside
  have cost := transfer h f m N (cutoff q) T (fun i hi => agree f L i (by omega))
  exact ⟨T,tp,Nat.le_trans lower (Nat.mul_le_mul_left 6612480 cost)⟩

/-- Both endpoint-oriented windows of any finite B₃ row have a fixed
first-moment tail above a cube-root-of-log-width normalized threshold. -/
theorem two_ends (f : Nat → Nat) (L : Nat) (ord : ∀i,i<L → f i<f (i+1)) (valid : ListTripleBridge.Unique (prefix f L))
    (q m N : Nat) (late : 131072^3≤q) (mp : 0<m) (inside : m*2^q≤N) (end_ : N≤L) :
    ∃T S,0<T ∧ 0<S ∧ q*T≤6612480*measure (selected m N (cutoff q) f) (weight f T) ∧
      q*S≤6612480*measure (selected m N (cutoff q) (FiniteRowReflection.reverse f L)) (weight (FiniteRowReflection.reverse f L) S) := by
  obtain ⟨T,tp,lower⟩ := finite f L ord valid q m N late mp inside end_
  obtain ⟨rev,valid_⟩ := FiniteRowReflection.reverse_row f L ord valid
  obtain ⟨S,sp,upper⟩ := finite _ L rev valid_ q m N late mp inside end_
  exact ⟨T,S,tp,sp,lower,upper⟩

end Erdos41.FiniteMovingGapRate
#print axioms Erdos41.FiniteMovingGapRate.transfer
#print axioms Erdos41.FiniteMovingGapRate.finite
#print axioms Erdos41.FiniteMovingGapRate.two_ends
