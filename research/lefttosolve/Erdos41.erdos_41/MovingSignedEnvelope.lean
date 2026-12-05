module
prelude
public import SmoothStretchCrossing

@[expose] public section
namespace Erdos41.MovingSignedEnvelope
open CrossingHorizon SmoothStretchCrossing

/-- A bound on consecutive gaps in a finite interval bounds the translated
value cubically at every rank at least as large as the starting index. -/
theorem from_steps (f : Nat → Nat) (b x G N : Nat) (bx : b≤x) (edge : b+x≤N)
    (step : ∀j,b≤j → j<N → f (j+1)≤f j+G*(j+1)^2) :
    segment f b x≤4*G*x^3 := by
  let U := G*(b+x)^2
  have climb (n : Nat) (le : n≤x) : f (b+n)≤f b+n*U := by
    induction n with
    | zero => simp
    | succ n ih =>
      have base := ih (by omega)
      have gap := step (b+n) (by omega) (by omega)
      have unit := Nat.mul_le_mul_left G (Nat.pow_le_pow_left (show b+n+1≤b+x by omega) 2)
      change G*(b+n+1)^2≤U at unit
      rw [Nat.succ_mul]
      change f (b+n+1)≤f b+(n*U+U)
      omega
  have local_ := climb x (Nat.le_refl _)
  have square := Nat.mul_le_mul_left G (Nat.pow_le_pow_left (show b+x≤2*x by omega) 2)
  change U≤G*(2*x)^2 at square
  have prod := Nat.mul_le_mul_left x square
  have eq : x*(G*(2*x)^2)=4*G*x^3 := by grind only
  rw [eq] at prod
  change f (b+x)-f b≤4*G*x^3
  omega

theorem from_cap (f : Nat → Nat) (d : Nat) (cap : ∀i,f i≤(d*(i+1))^3)
    (b x : Nat) (bp : 0<b) (bx : b≤x) : segment f b x≤(27*d^3)*x^3 := by
  have h := cap (b+x)
  have bound := Nat.pow_le_pow_left (Nat.mul_le_mul_left d (show b+x+1≤3*x by omega)) 3
  have eq : (d*(3*x))^3=(27*d^3)*x^3 := by grind only
  rw [eq] at bound
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans h bound)

/-- Near a selected scale, a local normalized bound costs at most 81
times that bound in units of the squared scale. -/
theorem at_scale (f : Nat → Nat) (inc : Increasing f) (b m G N : Nat) (bm : b≤m)
    (edge : b+8*m≤N) (j : Nat) (jm : j<8*m)
    (step : ∀i,b≤i → i<N → f (i+1)≤f i+G*(i+1)^2) :
    segment f b (j+1)≤segment f b j+(81*G)*(m*m) := by
  have s := step (b+j) (by omega) (by omega)
  have lo := mono inc (i:=b) (j:=b+j) (by omega)
  have h := Nat.mul_le_mul_left G (Nat.pow_le_pow_left (show b+j+1≤9*m by omega) 2)
  have eq : G*(9*m)^2=(81*G)*(m*m) := by grind only
  rw [eq] at h
  dsimp only [segment]; rw [←Nat.add_assoc]
  omega

end Erdos41.MovingSignedEnvelope
#print axioms Erdos41.MovingSignedEnvelope.from_steps
#print axioms Erdos41.MovingSignedEnvelope.from_cap
#print axioms Erdos41.MovingSignedEnvelope.at_scale
