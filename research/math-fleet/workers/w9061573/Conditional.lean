import Mathlib

/-! An exact finite obstruction to conditional harmonic contraction. Evaluation
uses kernel reduction, with no native_decide axioms or external arithmetic. -/
namespace Erdos25Conditional

def oldPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

def survivors : List ℕ :=
  ((List.range 349).map (·+1)).filter fun n => oldPrimes.all fun p => n % p != 0

def child (p : ℕ) : List ℕ :=
  survivors.filter fun n => decide (p ≤ n) && n % p == 4

def unionChildren : List ℕ :=
  survivors.filter fun n =>
    (decide (103 ≤ n) && n % 103 == 4) || (decide (109 ≤ n) && n % 109 == 4)

def harmonic : List ℕ → ℚ
  | [] => 0
  | n :: ns => (1 : ℚ) / n + harmonic ns

theorem first_trace : child 103 = [107,313] := by decide
theorem second_trace : child 109 = [113,331] := by decide
theorem joint_trace : unionChildren = [107,113,313,331] := by decide

-- The head mass is enclosed to six decimal places using exact rational arithmetic.
private theorem exact_survivors : survivors = [1,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349] := by decide

theorem exact_head_length : survivors.length = 51 := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem head_enclosure :
    (1294546:ℚ)/1000000 < harmonic survivors ∧
    harmonic survivors < (1294547:ℚ)/1000000 := by
  rw [exact_survivors]
  norm_num [harmonic]

theorem joint_failure :
    harmonic (child 103) ≤ harmonic survivors / 103 ∧
    harmonic (child 109) ≤ harmonic survivors / 109 ∧
    harmonic survivors * (211/11227:ℚ) < harmonic unionChildren := by
  rw [first_trace, second_trace, joint_trace]
  obtain ⟨low,high⟩ := head_enclosure
  norm_num [harmonic] at *
  constructor
  · linarith
  constructor <;> linarith

#print axioms first_trace
#print axioms head_enclosure
#print axioms joint_failure
end Erdos25Conditional
