module
prelude
public import ClampedCubicRun

@[expose] public section
namespace Erdos41.ClampedCubicRun

private theorem bracket (x : Nat) (pos : 0<x) (w : Nat) (top : x≤(16*w)^3) :
    ∃d,0<d ∧ (16*(d-1))^3<x ∧ x≤(16*d)^3 := by
  induction w with
  | zero => simp at top; omega
  | succ w ih =>
    cases Nat.lt_or_ge ((16*w)^3) x with
    | inl h => exact ⟨w+1,Nat.zero_lt_succ _,by simpa using h,top⟩
    | inr h => exact ih h

private theorem physical_cap (d j x : Nat) (large : 4096≤d)
    (before : (16*(d-1))^3<x) (hi : j≤2000*d) :
    51*j^3≤(50*2000000)*x := by
  have lin : (16*4095)*j≤(2000*4096)*(16*(d-1)) := by omega
  have cubed := Nat.pow_le_pow_left lin 3
  rw [Nat.mul_pow (16*4095) j,Nat.mul_pow (2000*4096) (16*(d-1))] at cubed
  have guard : 51*(2000*4096)^3≤(50*2000000)*(16*4095)^3 := by decide
  apply Nat.le_of_mul_le_mul_left (c:=(16*4095)^3) _ (by decide)
  calc (16*4095)^3*(51*j^3) = 51*((16*4095)^3*j^3) := by omega
       _ ≤ 51*((2000*4096)^3*(16*(d-1))^3) := Nat.mul_le_mul_left _ cubed
       _ = (51*(2000*4096)^3)*(16*(d-1))^3 := by omega
       _ ≤ ((50*2000000)*(16*4095)^3)*(16*(d-1))^3 := Nat.mul_le_mul_right _ guard
       _ ≤ ((50*2000000)*(16*4095)^3)*x := Nat.mul_le_mul_left _ (Nat.le_of_lt before)
       _ = (16*4095)^3*((50*2000000)*x) := by omega

/-- Convert the coefficient 51/50 shell at every large dilation into
consecutive shortfalls for the counting function on physical integers. -/
theorem counting_band (a count : Nat → Nat)
    (countBefore : ∀j t,0<j → t<a j → count t<j)
    (shell : Shell a 2000 51 50 4096)
    (x : Nat) (large : 2^48≤x) :
    ∃u v,x≤u ∧ u≤v ∧ v≤2000000*x ∧ x/100≤v+1-u ∧
      ∀t,u≤t → t≤v → 101*(count t)^3<100*t := by
  have witness : x≤(16*(x+1))^3 :=
    Nat.le_trans (by omega : x≤16*(x+1)) (Nat.le_pow (by decide))
  obtain ⟨d,dp,before,after⟩ := bracket x (by omega) (x+1) witness
  have big : 4096≤d := by
    cases Nat.lt_or_ge d 4096 with
    | inr h => exact h
    | inl h =>
      have lo := Nat.pow_le_pow_left (by omega : 16*d≤16*4095) 3
      have c : (16*4095)^3<(2:Nat)^48 := by decide
      omega
  obtain ⟨j,lo,hi,spike⟩ := shell d big
  have base : x≤j^3 := Nat.le_trans after (Nat.pow_le_pow_left lo 3)
  have bound := physical_cap d j x big before hi
  let u := (101*j^3+99)/100
  let v := 51*j^3/50
  refine ⟨u,v,?_,?_,?_,?_,?_⟩
  · dsimp [u]; omega
  · dsimp [u,v]; omega
  · dsimp [v]; omega
  · dsimp [u,v]; omega
  · intro t first last
    have tlt : t<a j := by dsimp [v] at last; omega
    have c := countBefore j t (by omega) tlt
    have smaller := Nat.pow_lt_pow_left c (by decide : (3:Nat)≠0)
    dsimp [u] at first
    omega

end Erdos41.ClampedCubicRun
#print axioms Erdos41.ClampedCubicRun.counting_band
