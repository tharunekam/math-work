module
prelude
public import MovingGapBlockCharge
public import CubicMovingGapRate

@[expose] public section
namespace Erdos41.CubicMovingHotBlocks
open CrossingHorizon CubicGapCharge CubicGapPartition WideDyadicHarmonic MovingRankTransfer CubicMovingGapRate
open CubicDeletionBox (pick pick_mem pick_nodup)

noncomputable def hot (q A T : Nat) (W : Nat → Nat) :=
  pick (fun b => T<2*A*W b) (List.range q)

/-- Lower total mass, an upper bound on the mass of every block, and
an explicit threshold yield a quantitative count of heavy blocks. -/
theorem count_hot (q A U T : Nat) (tp : 0<T) (W : Nat → Nat) (total : q*T≤A*measure (List.range q) W)
    (cap : ∀b,b<q → W b≤U*T) : q≤(2*A*U)*(hot q A T W).length := by
  classical
  let C := 2*A
  let P := fun b => T<C*W b
  let xs := List.range q
  let bs := hot q A T W
  have compare := StretchSums.mono xs (fun b => C*W b)
    (fun b => T+C*StretchSums.indicator P W b) (by
      intro b _
      by_cases p : P b
      · rw [StretchSums.indicator,if_pos p]; omega
      · rw [StretchSums.indicator,if_neg p,Nat.mul_zero,Nat.add_zero]
        change ¬T<C*W b at p; omega)
  rw [measure_mul,StretchSums.add,measure_mul,StretchSums.filtered] at compare
  have base := measure_cap xs (fun _ => T) T (fun _ _ => Nat.le_refl _)
  change measure xs (fun _ => T)≤(List.range q).length*T at base
  rw [List.length_range] at base
  have upper := measure_cap bs W (U*T) (fun b hb => cap b (List.mem_range.mp (pick_mem.mp hb).1))
  change C*measure xs W≤measure xs (fun _ => T)+C*measure bs W at compare
  have whole := Nat.le_trans compare (Nat.add_le_add base (Nat.mul_le_mul_left C upper))
  have two := Nat.mul_le_mul_left 2 total
  rw [←Nat.mul_assoc 2 A] at two
  change 2*(q*T)≤C*measure xs W at two
  have pay : q*T≤C*(bs.length*(U*T)) := by omega
  have eq : C*(bs.length*(U*T))=(2*A*U*bs.length)*T := by dsimp only [C]; ac_rfl
  rw [eq] at pay
  exact Nat.le_of_mul_le_mul_right pay tp

/-- A fixed positive proportion of every sufficiently long string of
dyadic rank blocks carries positive first-moment mass above a normalized
gap threshold growing as the cube root of the string length. -/
theorem frequency (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (d : Nat) (cap : ∀i,f i≤(d*(i+1))^3) (q m : Nat) (late : 131072^3≤q) (mp : 0<m) :
    ∃T bs,0<T ∧ bs.Nodup ∧ bs⊆List.range q ∧ q≤(2*6612480*(13122*d^3))*bs.length ∧
      ∀b∈bs,T<(2*6612480)*measure (selected (m*2^b) (m*2^(b+1)) (cutoff q) f) (weight f T) := by
  let K := cutoff q
  obtain ⟨T,tp,first_⟩ := first f inc valid q m (m*2^q) late mp (Nat.le_refl _)
  let W := fun b => measure (selected (m*2^b) (m*2^(b+1)) K f) (weight f T)
  let bs := hot q 6612480 T W
  have cap_ (b : Nat) (_ : b<q) : W b≤(13122*d^3)*T := by
    let a := m*2^b
    have eq : m*2^(b+1)=a+a := by rw [Nat.pow_succ,←Nat.mul_assoc]; change a*2=a+a; omega
    apply MovingGapBlockCharge.block f inc d cap a T (Nat.mul_pos mp (Nat.pow_pos (by decide)))
      _ (pick_nodup _ List.nodup_range)
    intro j hj
    obtain ⟨lo,hi,_⟩ := selected_mem.mp hj
    rw [eq] at hi
    exact ⟨lo,hi⟩
  have total := Nat.le_trans first_ (Nat.mul_le_mul_left 6612480 (MovingGapBlockCharge.cover f m q K T))
  exact ⟨T,bs,tp,pick_nodup _ List.nodup_range,fun _ hb => (pick_mem.mp hb).1,
    count_hot q 6612480 (13122*d^3) T tp W total cap_,fun _ hb => (pick_mem.mp hb).2⟩

end Erdos41.CubicMovingHotBlocks
#print axioms Erdos41.CubicMovingHotBlocks.count_hot
#print axioms Erdos41.CubicMovingHotBlocks.frequency
