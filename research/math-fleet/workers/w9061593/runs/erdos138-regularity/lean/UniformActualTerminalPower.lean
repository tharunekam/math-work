import OriginalQuarticGridTree

namespace E138Regularity.Higher
open Finset

/-- The logarithmic lower bound from the native cubic inverse gives an
ordinary natural power bound, uniform in the actual terminal prime. -/
theorem terminal_width_dominates_prime {p N : ℕ} (positive : 0<p) {R : ℝ} (rp : 0<R)
    (long : Real.exp (Real.log (p:ℝ)/R)≤(N:ℝ)) {T : ℕ} (large : R≤(T:ℝ)) :
    p≤N^T := by
  have ppos : 0<(p:ℝ) := by exact_mod_cast positive
  have npos : 0<(N:ℝ) := (Real.exp_pos _).trans_le long
  have none : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by exact_mod_cast npos)
  have logN := Real.log_nonneg none
  have comparison : Real.log (p:ℝ)/R≤Real.log (N:ℝ) := by
    calc
      _ = Real.log (Real.exp (Real.log (p:ℝ)/R)) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) long
  have next : Real.log (p:ℝ)≤(T:ℝ)*Real.log (N:ℝ) := calc
    _ ≤ Real.log (N:ℝ)*R := (div_le_iff₀ rp).mp comparison
    _ ≤ Real.log (N:ℝ)*(T:ℝ) := mul_le_mul_of_nonneg_left large logN
    _ = _ := mul_comm _ _
  have real : (p:ℝ)≤(N:ℝ)^T := calc
    _ = Real.exp (Real.log (p:ℝ)) := (Real.exp_log ppos).symm
    _ ≤ Real.exp ((T:ℝ)*Real.log (N:ℝ)) := Real.exp_le_exp.mpr next
    _ = _ := by rw [←Real.log_pow,Real.exp_log (pow_pos npos _)]
  exact_mod_cast real

/-- A single integer power controls every actual leaf width, including
when the two intermediate primes and the last width vary from one active
branch to another. This is the common scale needed for freezing a
polynomial on all sufficiently long signed pieces of the original host. -/
theorem OriginalQuarticGridTree.uniform_terminal_power {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β')
    (bp : 0<β') (unit : β'≤1) :
    ∃ T : ℕ, 0<T ∧ ∀ (i : ↥D.J) (j : ↥(D.next i).J),
      p<(C*C'^E)*((D.next i).leaf j).N^(E*E'*T) := by
  classical
  let δ := β'/(2:ℝ)^28
  let R := (2:ℝ)^104*Real.log (3/δ)^5
  have dp : 0<δ := by dsimp only [δ]; positivity
  have small : δ<3 := by
    dsimp only [δ]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [unit]
  have positiveLog : 0<Real.log (3/δ) := Real.log_pos ((one_lt_div dp).mpr small)
  have rp : 0<R := by dsimp only [R]; positivity
  let T := ⌈R⌉₊+1
  have large : R≤(T:ℝ) := (Nat.le_ceil R).trans (by dsimp only [T]; push_cast; linarith)
  refine ⟨T,Nat.zero_lt_succ _,?_⟩
  intro i j
  let A := D.next i
  let Z := A.leaf j
  have term : A.child≤Z.N^T := terminal_width_dominates_prime A.child_prime.pos rp Z.length_lower large
  have outerSide : D.L+2≤D.child := by have h := D.child_lower; have e := D.positive; omega
  have innerSide : A.L+2≤A.child := by have h := A.child_lower; have e := A.positive; omega
  have inner : D.child≤C'*(Z.N^T)^E' := A.power.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (innerSide.trans term) E'))
  calc
    p < C*(D.L+2)^E := D.power
    _ ≤ C*(C'*(Z.N^T)^E')^E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (outerSide.trans inner) E)
    _ = (C*C'^E)*Z.N^((T*E')*E) := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc]
    _ = _ := by rw [show T*E'*E=E*E'*T by ring]

end E138Regularity.Higher
