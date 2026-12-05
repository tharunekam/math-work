module
prelude
public import CrossingBudget

@[expose] public section
namespace Erdos41.CrossingGapSpikes
open CrossingHorizon CrossingBudget

private theorem power_mono {a i j : Nat} (pos : 0<a) (le : i≤j) : a^i≤a^j := by
  have eq : i+(j-i)=j := by omega
  calc
    a^i≤a^i*a^(j-i) := Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)
    _=a^j := by rw [←Nat.pow_add,eq]

/-- Every infinite B₃ sequence has arbitrarily large gap-to-rank-squared
ratios. This finite-box argument uses only natural arithmetic. -/
theorem no_bound (f : Nat → Nat) (G : Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun a => ∃i,f i=a)) : ¬Gaps f G := by
  intro gap
  obtain ⟨D,_,horizon⟩ := CrossingHorizon.horizon f G inc valid gap
  let H := G*(D+1)^2
  let L := 2*H+2
  let base := 16^L
  let m := fun j : Nat => base*4^j
  let r := fun j : Nat => 16^(L-j)
  let n := (base*base)*16^L
  have basepos : 0<base := Nat.pow_pos (by decide : 0<16)
  have mpos (j : Nat) : 0<m j := Nat.mul_pos basepos (Nat.pow_pos (by decide : 0<4))
  have cap (j : Nat) : r j≤m j := by
    have a : 16^(L-j)≤16^L := power_mono (by decide) (by omega)
    exact Nat.le_trans a (Nat.le_mul_of_pos_right base (Nat.pow_pos (by decide : 0<4)))
  have count (j : Nat) (lt : j<L) : m j*m j*r j=n := by
    have pair : 4^j*4^j=16^j := by rw [←Nat.mul_pow]
    have ex : j+(L-j)=L := by omega
    calc
      m j*m j*r j=(base*base)*((4^j*4^j)*16^(L-j)) := by dsimp [m,r]; ac_rfl
      _=n := by rw [pair,←Nat.pow_add 16 j (L-j),ex]
  have disjoint (i j : Nat) (lt : i<j) : 2*m i≤m j := by
    have b : 4^(i+1)≤4^j := power_mono (by decide) (by omega)
    rw [Nat.pow_succ] at b
    have c := Nat.mul_le_mul_left base b
    rw [←Nat.mul_assoc] at c
    change 2*(base*4^i)≤base*4^j
    omega
  have bound := packed f G D L n m r inc valid gap horizon (fun j _ => mpos j)
    (fun j _ => cap j) count (fun i j lt _ => disjoint i j lt)
  have npos : 0<n := Nat.mul_pos (Nat.mul_pos basepos basepos) (Nat.pow_pos (by decide : 0<16))
  change (2*H+2)*n≤2*(H*n)+1 at bound
  rw [Nat.add_mul,Nat.mul_assoc] at bound
  omega

theorem unbounded_tail (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun a => ∃i,f i=a)) (G N : Nat) :
    ∃i,N≤i ∧ f i+G*(i+1)^2<f (i+1) := by
  apply Classical.byContradiction
  intro no
  let K := max G (f N)
  apply no_bound f K inc valid
  intro i
  by_cases high : N≤i
  · have localBound : f (i+1)≤f i+G*(i+1)^2 :=
      Nat.le_of_not_gt (fun gt => no ⟨i,high,gt⟩)
    exact Nat.le_trans localBound (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) _)
  · have small := mono inc (i:=i+1) (j:=N) (by omega)
    have p : 0<(i+1)^2 := Nat.pow_pos (Nat.succ_pos _)
    have k := Nat.le_mul_of_pos_right K p
    have fn : f N≤K := Nat.le_max_right _ _
    omega

end Erdos41.CrossingGapSpikes
#print axioms Erdos41.CrossingGapSpikes.no_bound
#print axioms Erdos41.CrossingGapSpikes.unbounded_tail
