module
public import CodeEnergy

@[expose] public section
namespace Erdos1191.UniformCounts
open Finset EndpointTriangle EndpointScale

private theorem scale (n : ℕ) : ((2:ℕ)^n)^2=4^n := by
  rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; rfl

/-- A critical lower count at each scale forces a quantitative cumulative
lower bound. No assumption is needed on the upper counts. -/
theorem aggregate_lower (b : ℕ → ℕ) (A J k : ℕ) (late : 2*(J+1)≤k)
    (counts : ∀ j≥J, 4^j ≤ A*(j+1)*(count b (j+1))^2) :
    k*4^k ≤ 16*A*(aggregate b k)^2 := by
  let W (t : ℕ) := 2^t*count b (k-t)
  let I := range (k-J)
  have ip : I.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨t,ht,minimal⟩ := exists_min_image I W ip
  have member := mem_range.mp ht
  let j := k-t-1
  have jlate : J≤j := by dsimp [j]; omega
  have fill : j+1=k-t := by dsimp [j]; omega
  have idx : t+(j+1)=k := by omega
  have point : 4^k≤4*A*k*(W t)^2 := by
    have base := counts j jlate
    have cmp := Nat.mul_le_mul_right ((count b (j+1))^2) (Nat.mul_le_mul_left A (show j+1≤k by omega))
    have first := Nat.mul_le_mul_left (4*4^t) (base.trans cmp)
    have eq : (4:ℕ)^k = 4*(4^t)*4^j := by
      calc _ = 4^(t+(j+1)) := by rw [idx]
           _ = _ := by rw [pow_add (4:ℕ) t (j+1),pow_succ (4:ℕ) j]; ring
    rw [eq]
    dsimp [W]
    rw [mul_pow,scale,←fill]
    nlinarith only [first]
  have mass : (k-J)*W t≤aggregate b k := by
    have low := sum_le_sum (s:=I) (f:=fun _ => W t) minimal
    have sub : I ⊆ range (k+1) := range_subset_range.mpr (by omega)
    have big := sum_le_sum_of_subset_of_nonneg (f:=W) sub (by intros; exact Nat.zero_le _)
    simpa [I,aggregate,W] using low.trans big
  have width : k*W t≤2*aggregate b k := by
    have comp := Nat.mul_le_mul_right (W t) (show k≤2*(k-J) by omega)
    nlinarith only [mass,comp]
  have near := Nat.pow_le_pow_left width 2
  have endbound := Nat.mul_le_mul_left (4*A*k) near
  have start := Nat.mul_le_mul_left (k^2) point
  by_contra! bad
  have narrow := Nat.mul_lt_mul_of_pos_left bad (show 0<k by omega)
  nlinarith only [start,endbound,narrow]

/-- Uniform positive upper and lower mean bounds force a pointwise critical
upper count on every sufficiently large dyadic scale. -/
theorem critical_upper (b : ℕ → ℕ) (h : Consistent b) (m M J k : ℕ) (late : 2*(J+1)≤k)
    (lower : ∀ j≥J,4^j≤m*value b (4^j)) (upper : value b (4^k)≤M*4^k) :
    k*(count b k)^2 ≤ (1067008*m^2*M^2+1)*4^k := by
  let C := count b k
  let D := aggregate b k
  let X := (4:ℕ)^k
  have cumulative := aggregate_lower b (1042*m^2) J k late
    (fun j hj => CodeEnergy.count_lower b h j m (lower j hj))
  change k*X≤16*(1042*m^2)*D^2 at cumulative
  have rect := (code_bounds b h k).1.trans (Nat.mul_le_mul_left 4 upper)
  change (C-1)*D ≤ 4*(M*X) at rect
  have xpos : 0<X := Nat.pow_pos (by decide)
  change k*C^2 ≤ (1067008*m^2*M^2+1)*X
  by_cases tiny : C≤1
  · have size := Nat.mul_le_mul_left k (Nat.pow_le_pow_left tiny 2)
    have horizon (n : ℕ) : n ≤ 4^n := by
      induction n with
      | zero => decide
      | succ n ih =>
        have pos := Nat.pow_pos (a:=4) (n:=n) (by decide)
        rw [pow_succ]; omega
    have hX : k≤X := horizon k
    have more := Nat.le_mul_of_pos_left X (show 0<1067008*m^2*M^2+1 by omega)
    simpa only [one_pow,Nat.mul_one] using size.trans (by simpa using hX.trans more)
  · have double : C≤2*(C-1) := by omega
    have small := (Nat.mul_le_mul_right D double).trans (by
      nlinarith only [rect] : 2*(C-1)*D≤8*(M*X))
    have sq := Nat.pow_le_pow_left small 2
    have hi := Nat.mul_le_mul_left (16*(1042*m^2)) sq
    have lo := Nat.mul_le_mul_left (C^2) cumulative
    by_contra! bad
    have more := Nat.mul_lt_mul_of_pos_left bad xpos
    nlinarith only [lo,hi,more,Nat.zero_le (X*X)]

/-- A two-sided bounded positive mean forces population doubling over a
fixed number of scales at every sufficiently large position. -/
theorem fixed_jumps (b : ℕ → ℕ) (h : Consistent b) (m M J : ℕ)
    (lower : ∀ j≥J,4^j≤m*value b (4^j))
    (upper : ∀ j≥J,value b (4^j)≤M*4^j) :
    ∃ w L : ℕ, 0<w ∧ ∀ j≥L, 2*count b j<count b (j+w) := by
  let B := 1067008*m^2*M^2+1
  let H := 8336*m^2*B+1
  let w := H+1
  refine ⟨w,2*(J+w+1),by dsimp [w]; omega,?_⟩
  intro j late
  have jpos : 0<j := by omega
  have big := critical_upper b h m M J j (by omega) lower (upper _ (by omega))
  change j*(count b j)^2 ≤ B*4^j at big
  have low := CodeEnergy.count_lower b h (j+H) m (lower _ (by omega))
  change 4^(j+H) ≤ 1042*m^2*(j+w)*(count b (j+w))^2 at low
  by_contra! bounded
  have sq := Nat.pow_le_pow_left bounded 2
  have iwide : j+w≤2*j := by omega
  have cmp := Nat.mul_le_mul iwide sq
  have weighted := Nat.mul_le_mul_left (1042*m^2) cmp
  have translated := Nat.mul_le_mul_left (8336*m^2) big
  have grows (n : ℕ) : n≤4^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have pos := Nat.pow_pos (a:=4) (n:=n) (by decide)
      rw [pow_succ]; omega
  have enough : 8336*m^2*B < 4^H := (show 8336*m^2*B<H by dsimp [H]; omega).trans_le (grows H)
  have lateG := Nat.mul_lt_mul_of_pos_left enough (Nat.pow_pos (a:=4) (n:=j) (by decide))
  rw [pow_add] at low
  nlinarith only [low,weighted,translated,lateG]

end Erdos1191.UniformCounts
#print axioms Erdos1191.UniformCounts.aggregate_lower
#print axioms Erdos1191.UniformCounts.critical_upper

#print axioms Erdos1191.UniformCounts.fixed_jumps
