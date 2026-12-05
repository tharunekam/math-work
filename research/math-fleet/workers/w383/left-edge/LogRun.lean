import AdaptiveRun
import ClockSpacing

/-! A fully quantified logarithmic deficit for each color in the single-seed center. -/
namespace Rule30AdaptiveRun
open Rule30LeftClocks Rule30PairSeparation

private theorem twice_le_pow (s : Nat) (hs : 0<s) : 2*s≤2^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases z : s=0
    · subst s; decide
    · have prev := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem logarithmic_run_bound (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x)
    (law : RuleLaw x) (a s n : Nat) (b : Bool) (hs : 0<s) (age : 2^(2*s+7)≤a)
    (run : ∀t<n, x (a+t) 0=b) : n≤a-5*s := by
  have edge (t : Nat) : site x 2 t=true := by
    unfold site
    rw [show ((2:Nat):Int)-2-(t:Int)= -(t:Int) by omega]
    exact (Rule30WhiteGap.edges x law seed t).1
  let M := 2^s
  let P := clock (site x) (5*s+2)
  have cap : P≤M := five_power_bound (site_base x seed law) edge (site_chain x law) s
  have scale : 2*s≤M := twice_le_pow s hs
  have p1 : 8*P≤8*M := by omega
  have p2 : 5*s+8*P+8≤15*M := by omega
  have eq : 2^(2*s+7)=128*(M*M) := by
    rw [show 2*s+7=7+(s+s) by omega,Nat.pow_add,Nat.pow_add]
    rfl
  apply run_le_from_clock x seed law a (5*s) n b ?_ run
  change 8*P*(5*s+8*P+8)≤a
  calc
    8*P*(5*s+8*P+8) ≤ (8*M)*(15*M) := Nat.mul_le_mul p1 p2
    _ = (8*15)*(M*M) := by ac_rfl
    _ ≤ 128*(M*M) := Nat.mul_le_mul_right (M*M) (by decide)
    _ = 2^(2*s+7) := eq.symm
    _ ≤ a := age

/-- For every requested additive saving, eventually every constant-color
center run is at least that many rows shorter than its starting age. -/
theorem unbounded_deficit (x : Nat → Int → Bool) (seed : Rule30WhiteGap.single x)
    (law : RuleLaw x) (K : Nat) :
    ∃A, ∀a, A≤a → ∀n b, (∀t<n, x (a+t) 0=b) → n≤a-K := by
  refine ⟨2^(2*(K+1)+7),?_⟩
  intro a age n b run
  have bound := logarithmic_run_bound x seed law a (K+1) n b (by omega) age run
  omega

end Rule30AdaptiveRun
#print axioms Rule30AdaptiveRun.logarithmic_run_bound
#print axioms Rule30AdaptiveRun.unbounded_deficit
