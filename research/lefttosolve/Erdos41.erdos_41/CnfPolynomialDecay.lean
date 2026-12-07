module
prelude
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import CountCubicTendsto

@[expose] public section
namespace Erdos41.CnfPolynomialDecay
open Filter
open scoped Topology

/-- An explicit cubic bound in the digit horizon forces all integer counting
prices eventually. Thus the normalized physical count actually converges. -/
theorem eventually_below (c : Nat → Nat) (b C : Nat) (hb : 1<b)
    (words : ∀ N J : Nat,N<b^J → c N≤C*(J+1)^3) (p : Nat) :
    ∃ start : Nat,∀ N,start≤N → p*(c N)^3<N := by
  let L := p*C^3*11^9
  have two : 2≤b := hb
  have b10 : 1<b^10 := (show 1<(2:Nat)^10 by decide).trans_le (Nat.pow_le_pow_left two 10)
  refine ⟨(b^10)^L,?_⟩
  intro N late
  have pos : 0<(b^10)^L := Nat.pow_pos (Nat.pow_pos (by omega : 0<b))
  let t := Nat.log (b^10) N
  have lo : (b^10)^t≤N := Nat.pow_log_le_self _ (by omega)
  have big : L≤t := Nat.le_log_of_pow_le b10 late
  have hi : N<b^(10*(t+1)) := by
    simpa only [Nat.pow_mul] using Nat.lt_pow_succ_log_self b10 N
  have tested := words N (10*(t+1)) hi
  have width : 10*(t+1)+1≤11*(t+1) := by omega
  have small : c N≤C*(11*(t+1))^3 :=
    tested.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left width 3))
  have power : (t+1)^10≤(b^10)^t := by
    have step : t+1≤2^t := Nat.lt_two_pow_self
    calc
      (t+1)^10 ≤ (b^t)^10 := Nat.pow_le_pow_left (step.trans (Nat.pow_le_pow_left two t)) 10
      _ = (b^10)^t := by rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm t 10]
  calc
    p*(c N)^3 ≤ p*(C*(11*(t+1))^3)^3 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left small 3)
    _ = L*(t+1)^9 := by dsimp [L]; ring
    _ < (t+1)*(t+1)^9 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ = (t+1)^10 := by ring
    _ ≤ N := power.trans lo

theorem zero (c : Nat → Nat) (b C : Nat) (hb : 1<b)
    (words : ∀ N J : Nat,N<b^J → c N≤C*(J+1)^3) :
    Tendsto (fun N : Nat => (c N : ℝ)/(N : ℝ)^(1/3 : ℝ)) atTop (𝓝 0) :=
  CountCubicTendsto.zero c (eventually_below c b C hb words)

end Erdos41.CnfPolynomialDecay
#print axioms Erdos41.CnfPolynomialDecay.eventually_below
#print axioms Erdos41.CnfPolynomialDecay.zero
