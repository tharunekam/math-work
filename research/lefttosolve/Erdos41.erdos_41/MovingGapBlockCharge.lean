module
prelude
public import MovingRankSurge

@[expose] public section
namespace Erdos41.MovingGapBlockCharge
open CrossingBoxes CrossingHorizon CubicGapCharge CubicGapPartition WideDyadicHarmonic MovingRankTransfer
open CubicDeletionBox (pick pick_mem pick_nodup)

/-- A dyadic rank block has bounded total normalized gap mass under a
cubic cap. Any subset of its ranks obeys the same integer bound. -/
theorem block (f : Nat → Nat) (inc : Increasing f) (d : Nat) (cap : ∀i,f i≤(d*(i+1))^3)
    (a T : Nat) (ap : 0<a) (xs : List Nat) (nd : xs.Nodup) (pos : ∀j∈xs,a≤j ∧ j<a+a) :
    measure xs (weight f T)≤13122*d^3*T := by
  let g := fun i => gap f (a+i)
  have send := weighted xs (List.range a) (fun j => j-a) (fun j => a^3*weight f T j)
    (fun i => (486*T)*g i) nd
    (by intro j hj; have h := pos j hj; exact List.mem_range.mpr (by omega))
    (by intro i hi j hj eq; have a1 := (pos i hi).1; have a2 := (pos j hj).1; omega)
    (by
      intro j hj
      have low := (pos j hj).1
      have le := Nat.pow_le_pow_left (show a≤rank j by dsimp only [rank]; omega) 3
      have t := Nat.mul_le_mul_right (weight f T j) le
      have unit : (rank j)^3*weight f T j≤486*T*gap f j := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
      have h := Nat.le_trans t unit
      simpa only [g,show a+(j-a)=j by omega] using h)
  rw [measure_mul,measure_mul] at send
  have tel : measure (List.range a) g=f (a+a)-f a := MovingRankSurge.telescope f inc a a
  rw [tel] at send
  have upper := Nat.mul_le_mul_left d (show a+a+1≤3*a by omega)
  have height := Nat.le_trans (cap (a+a)) (Nat.pow_le_pow_left upper 3)
  have total := Nat.le_trans (Nat.sub_le (f (a+a)) (f a)) height
  have paid := Nat.le_trans send (Nat.mul_le_mul_left (486*T) total)
  have eq : 486*T*(d*(3*a))^3=a^3*(13122*d^3*T) := by grind only
  rw [eq] at paid
  exact Nat.le_of_mul_le_mul_left paid (Nat.pow_pos ap)

theorem bracket (m q j : Nat) (low : m≤j) (high : j<m*2^q) :
    ∃b,b<q ∧ m*2^b≤j ∧ j<m*2^(b+1) := by
  induction q with
  | zero => simp only [Nat.pow_zero,Nat.mul_one] at high; omega
  | succ q ih =>
    by_cases early : j<m*2^q
    · obtain ⟨b,bq,lo,hi⟩ := ih early
      exact ⟨b,by omega,lo,hi⟩
    · exact ⟨q,Nat.lt_succ_self _,by omega,high⟩

/-- Assign selected ranks to their dyadic blocks; this preserves all of
their integer weights with the same denominator T. -/
theorem cover (f : Nat → Nat) (m q K T : Nat) :
    measure (selected m (m*2^q) K f) (weight f T)≤
      measure (List.range q) (fun b => measure (selected (m*2^b) (m*2^(b+1)) K f) (weight f T)) := by
  classical
  let xs := selected m (m*2^q) K f
  let ys := fun b => selected (m*2^b) (m*2^(b+1)) K f
  have find_ (j : Nat) (hj : j∈xs) := bracket m q j (selected_mem.mp hj).1 (selected_mem.mp hj).2.1
  let tag := fun j => if yes : j∈xs then Classical.choose (find_ j yes) else 0
  have law (j : Nat) (hj : j∈xs) : tag j<q ∧ m*2^(tag j)≤j ∧ j<m*2^(tag j+1) := by
    simpa only [tag,dif_pos hj] using Classical.choose_spec (find_ j hj)
  have put := weighted xs (family (List.range q) ys) (fun j => (tag j,j)) (weight f T)
    (fun a => weight f T a.2) (pick_nodup _ List.nodup_range)
    (by
      intro j hj
      obtain ⟨i,lo,hi⟩ := law j hj
      exact mem_family.mpr ⟨List.mem_range.mpr i,selected_mem.mpr ⟨lo,hi,(selected_mem.mp hj).2.2⟩⟩)
    (fun _ _ _ _ eq => congrArg Prod.snd eq) (fun _ _ => Nat.le_refl _)
  rw [StretchSums.fibers] at put
  exact put

end Erdos41.MovingGapBlockCharge
#print axioms Erdos41.MovingGapBlockCharge.block
#print axioms Erdos41.MovingGapBlockCharge.cover
