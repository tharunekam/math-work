module
prelude
public import MovingRankTransfer

@[expose] public section
namespace Erdos41.MovingRankSurge
open CrossingHorizon CubicGapCharge CubicGapPartition WideDyadicHarmonic MovingRankTransfer
open CubicDeletionBox (pick pick_mem pick_nodup)

theorem telescope (f : Nat → Nat) (inc : Increasing f) (m n : Nat) :
    measure (List.range n) (fun i => gap f (m+i))=f (m+n)-f m := by
  induction n with
  | zero => simp [WideDyadicHarmonic.measure]
  | succ n ih =>
    rw [List.range_succ,StretchSums.append,ih]
    have lo := mono inc (Nat.le_add_right m n)
    have hi := mono inc (i:=m+n) (j:=m+n+1) (by omega)
    change f (m+n)-f m+(gap f (m+n)+0)=f (m+(n+1))-f m
    have next : f (m+(n+1))=f (m+n+1) := by rw [Nat.add_assoc]
    rw [next]; dsimp only [gap]; omega

/-- The first m gaps already cover the integer harmonic budget if their
total growth exceeds the contribution from all small gaps by 8qm³. -/
theorem surge (f : Nat → Nat) (inc : Increasing f) (K q m N : Nat) (mp : 0<m) (edge : 2*m≤N)
    (grow : (4*K+8*q)*m^3≤f (m+m)-f m) :
    ∃T,0<T ∧ q*T≤measure (selected m N K f) (weight f T) := by
  classical
  let xs := List.range m
  let G := fun i => gap f (m+i)
  let P := fun i => K*(rank (m+i))^2<G i
  let B := K*(2*m)^2
  let T := (2*m)^3
  have edgeRank (i : Nat) (hi : i∈xs) : rank (m+i)≤2*m := by
    have h := List.mem_range.mp hi
    dsimp only [rank]; omega
  have split := StretchSums.mono xs G (fun i => B+StretchSums.indicator P G i) (by
    intro i hi
    by_cases h : P i
    · rw [StretchSums.indicator,if_pos h]; omega
    · have small : G i≤K*(rank (m+i))^2 := by change ¬K*(rank (m+i))^2<G i at h; omega
      have cap := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (edgeRank i hi) 2)
      rw [StretchSums.indicator,if_neg h,Nat.add_zero]
      exact Nat.le_trans small cap)
  rw [StretchSums.add,StretchSums.filtered] at split
  have baseline := measure_cap xs (fun _ => B) B (fun _ _ => Nat.le_refl _)
  change measure xs (fun _ => B)≤(List.range m).length*B at baseline
  rw [List.length_range] at baseline
  have length : m*B=4*K*m^3 := by dsimp only [B]; grind only
  rw [length] at baseline
  have main : measure xs G=f (m+m)-f m := telescope f inc m m
  rw [main] at split
  have normal : (4*K+8*q)*m^3=4*K*m^3+q*T := by dsimp only [T]; grind only
  rw [normal] at grow
  have pay : q*T≤measure (pick P xs) G := by omega
  have transfer : measure (pick P xs) G≤measure (selected m N K f) (weight f T) := by
    apply weighted _ _ (fun i => m+i) _ _ (pick_nodup _ List.nodup_range)
    · intro i hi
      obtain ⟨bound,big⟩ := pick_mem.mp hi
      have upper := List.mem_range.mp bound
      exact selected_mem.mpr ⟨by omega,by omega,big⟩
    · intro x _ y _ eq; omega
    · intro i hi
      have small := Nat.pow_le_pow_left (edgeRank i (pick_mem.mp hi).1) 3
      change (rank (m+i))^3≤T at small
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos (m+i)))).2
      have raw := Nat.mul_le_mul_left (G i) small
      have grow_ := Nat.le_mul_of_pos_left (G i*T) (by decide : 0<486)
      have flat : 486*(G i*T)=486*T*gap f (m+i) := by dsimp only [G]; ac_rfl
      rw [flat] at grow_
      exact Nat.le_trans raw grow_
  exact ⟨T,Nat.pow_pos (Nat.mul_pos (by decide) mp),Nat.le_trans pay transfer⟩

end Erdos41.MovingRankSurge
#print axioms Erdos41.MovingRankSurge.telescope
#print axioms Erdos41.MovingRankSurge.surge
