import W51WhitePhaseCount
import W51WaveSharpResult

/-! A sparse-white period bound for every number of white phases,
from the 262144-case shield law. The backward count is the argument
of Rule30SparseWhitePeriods, with the improved verified readiness
cost 7*j-floor(j/5)+2 inserted at every preceding white phase. -/
namespace W51.SharpWhitePeriods

open W51.SevenHistory W51.BlackWave W51.ShieldTable W51.SharpBlackShield
open W51.SparseWhiteExtremal

def span := spanWith W51.WaveSharp.budget

def previous := spanWith (fun j => 7*j+2)

private theorem mono (a b : Nat) (le : a≤b) :
    W51.WaveSharp.budget a≤W51.WaveSharp.budget b := by
  unfold W51.WaveSharp.budget
  omega

/-- At any onset, a period is at most span(k) where k is its exact
number of white phases, independent of the spacing of those phases. -/
theorem period_bound (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) :
    P≤span (count (fun t => s t 0) T P) := by
  apply period_le_span W51.WaveSharp.budget mono s start update T P positive clock
  intro A B r j first second ready same n early
  exact W51.WaveSharp.physical_of_certificate rank local_law s s update update
    A B r j 0 0 first second ready same n early

/-- Strict improvement to the earlier 7*j+2 scan for all k≥3. -/
theorem smaller (k : Nat) : span (k+3)<previous (k+3) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show k+1+3=(k+3)+1 by omega]
    change span (k+3)+W51.WaveSharp.budget (span (k+3)/4+1)<
      previous (k+3)+(7*(previous (k+3)/4+1)+2)
    unfold W51.WaveSharp.budget
    omega

theorem step_bound (d : Nat) :
    10*(d+W51.WaveSharp.budget (d/4+1))≤27*d+96 := by
  unfold W51.WaveSharp.budget
  omega

/-- A closed upper bound for all iterates of the sharpened scan. -/
theorem geometric (k : Nat) : 10^k*(17*span k+96)≤96*27^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have step := step_bound (span k)
    have normalized : 10*(17*span (k+1)+96)≤27*(17*span k+96) := by
      change 10*(17*(span k+W51.WaveSharp.budget (span k/4+1))+96)≤_
      omega
    calc
      10^(k+1)*(17*span (k+1)+96) = 10^k*(10*(17*span (k+1)+96)) := by
        rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 10^k*(27*(17*span k+96)) := Nat.mul_le_mul_left _ normalized
      _ = 27*(10^k*(17*span k+96)) := Nat.mul_left_comm _ _ _
      _ ≤ 27*(96*27^k) := Nat.mul_le_mul_left _ ih
      _ = 96*27^(k+1) := by
        rw [Nat.pow_succ,Nat.mul_left_comm 27 96,Nat.mul_comm 27 (27^k)]

theorem period_geometric (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) :
    let k := count (fun t => s t 0) T P
    10^k*(17*P+96)≤96*27^k := by
  let k := count (fun t => s t 0) T P
  have b : P≤span k := period_bound s start update T P positive clock
  exact Nat.le_trans (Nat.mul_le_mul_left (10^k) (show 17*P+96≤17*span k+96 by omega))
    (geometric k)

theorem first_values : span 0=0 ∧ span 1=9 ∧ span 2=32 ∧ span 3=96 ∧
    span 4=268 ∧ span 5=733 ∧ span 6=1987 := by decide +kernel

/-- The abstract backward scan starts at a white phase. At distance
D i it meets a run of g i blacks followed by that white tick. Every
relay whose horizon contains the starting phase must be too expensive. -/
def Admissible (D g : Nat → Nat) (k : Nat) : Prop :=
  D 0=0 ∧ ∀ i, i<k → D (i+1)=D i+g i+1 ∧
    ∀ j, D i<4*j → g i<W51.WaveSharp.budget j

theorem maximal (D g : Nat → Nat) (k : Nat) (allowed : Admissible D g k) :
    D k≤span k := by
  have bound (i : Nat) (inside : i≤k) : D i≤span i := by
    induction i with
    | zero => simpa only [allowed.1] using (Nat.le_refl (span 0))
    | succ i ih =>
      have before := ih (by omega)
      obtain ⟨step,gap⟩ := allowed.2 i (by omega)
      have cost := gap (D i/4+1) (by omega)
      have higher := mono (D i/4+1) (span i/4+1) (by omega)
      change D (i+1)≤span i+W51.WaveSharp.budget (span i/4+1)
      omega
  exact bound k (Nat.le_refl _)

def extremalGap (i : Nat) := W51.WaveSharp.budget (span i/4+1)-1

/-- The numerical envelope is attained by abstract gap schedules at
every length. No physical realization of these schedules is asserted. -/
theorem attained (k : Nat) : Admissible span extremalGap k := by
  refine ⟨rfl,?_⟩
  intro i _
  have positive : 0<W51.WaveSharp.budget (span i/4+1) := by
    unfold W51.WaveSharp.budget
    omega
  constructor
  · change span i+W51.WaveSharp.budget (span i/4+1)=span i+(W51.WaveSharp.budget (span i/4+1)-1)+1
    omega
  · intro j covers
    have compare := mono (span i/4+1) j (by omega)
    unfold extremalGap
    omega

#print axioms maximal
#print axioms attained
#print axioms period_bound
#print axioms smaller
#print axioms step_bound
#print axioms geometric
#print axioms period_geometric
#print axioms first_values
end W51.SharpWhitePeriods
