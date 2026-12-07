module
prelude
public import CriticalGapComparisonStrips

@[expose] public section
namespace Erdos41.CriticalGapConsecutiveStrips

/-- At geometric aspect t, both comparison strips contain explicit disjoint runs of
floor(R/(t+1))+1 consecutive integers. The first begins at the genuine anchor. -/
theorem positions (t R a i j : Nat) (large : 128≤t) (width : 0<R) (before : R≤a)
    (left : i≤R/(t+1)) (right : j≤R/(t+1)) :
    a≤a+i ∧ a+i<a+R-j ∧ a+R-j≤a+R ∧
      t*(a+i)≤(t+1)*a ∧ t*(a+R)≤(t+1)*(a+R-j) := by
  let d := R/(t+1)
  have budget : (t+1)*d≤R := Nat.mul_div_le R (t+1)
  have small : 3*d≤R := Nat.le_trans (Nat.mul_le_mul_right d (show 3≤t+1 by omega)) budget
  have li : i≤d := left
  have rj : j≤d := right
  have ib := Nat.le_trans (Nat.mul_le_mul_left (t+1) li) budget
  have jb := Nat.le_trans (Nat.mul_le_mul_left (t+1) rj) budget
  have it := Nat.le_trans (Nat.mul_le_mul_right i (Nat.le_succ t)) ib
  have jle : j≤a+R := by omega
  have split := Nat.sub_add_cancel jle
  have prod : (t+1)*(a+R)=(t+1)*(a+R-j)+(t+1)*j := by
    calc
      _ = (t+1)*((a+R-j)+j) := by rw [split]
      _ = _ := Nat.mul_add ..
  have mult : (t+1)*(a+R)=t*(a+R)+(a+R) := Nat.succ_mul .. 
  refine ⟨by omega,by omega,by omega,?_,by omega⟩
  rw [Nat.mul_add,Nat.succ_mul]
  omega

/-- Simultaneous profile separation on all ordered pairs of points in the two runs. -/
theorem paired (G : Nat → Nat) (monotone : ∀ i j, i≤j → G i≤G j) (L R a : Nat)
    (large : 0<L) (width : 0<R) (before : R≤a) (aspect : a≤L*R)
    (drop : 4*a*(G (a+R))^3*a^2 < (4*a-R)*(G a)^3*(a+R)^2)
    (i j : Nat) (left : i≤R/(128*L+1)) (right : j≤R/(128*L+1)) :
    (128*L)*(G (a+R-j))^3*(a+i)^2 <
      (128*L-16)*(G (a+i))^3*(a+R-j)^2 := by
  let t := 128*L
  have full : 128≤t := by dsimp [t]; omega
  obtain ⟨above,_,below,hx,hz⟩ := positions t R a i j full width before left right
  have rate := CriticalGapComparisonStrips.rescale L a R ((G a)^3) ((G (a+R))^3)
    large before aspect drop
  have sep := CriticalGapComparisonStrips.compare t a (a+R) (a+i) (a+R-j) ((G a)^3)
    ((G (a+R))^3) full hx hz rate
  have h0 := Nat.pow_le_pow_left (monotone _ _ below) 3
  have h1 := Nat.pow_le_pow_left (monotone _ _ above) 3
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left t h0))
    (Nat.lt_of_lt_of_le sep (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (t-16) h1)))

end Erdos41.CriticalGapConsecutiveStrips
#print axioms Erdos41.CriticalGapConsecutiveStrips.positions
#print axioms Erdos41.CriticalGapConsecutiveStrips.paired
