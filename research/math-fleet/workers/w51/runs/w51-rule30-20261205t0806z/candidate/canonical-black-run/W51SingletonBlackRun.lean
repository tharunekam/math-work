import FormalConjectures.Other.Rule30
import W51ForcedPhysicalBlackRun

/-! At a black singleton center, onebluecloud's sponsor theorem
`Rule30RunReadoutFactors.black_order` already gives the exact length:
its center-inclusive U is 1+2n and 3U+1=2(3n+2). The second theorem
here returns the full western row after that length. -/
namespace W51.SingletonBlackRun

open Rule30 W51.PhysicalBlackRun

def western (T : Nat) := packed state T 0 T

private theorem evolution : W51.SevenHistory.Evolves state := fun _ _ => rfl

private theorem outside (T : Nat) (i : Int) (far : i < -(T : Int)) : state T i=false := by
  induction T generalizing i with
  | zero => simp [show i≠0 by omega]
  | succ T ih =>
    change xor (state T (i-1)) (state T i || state T (i+1))=false
    rw [ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    rfl

private theorem finite (T : Nat) (j : Nat) (far : T≤j) : west state T 0 0 j=false := by
  change state T (0-((j+1 : Nat) : Int))=false
  exact outside T _ (by omega)

theorem center_clock (T d : Nat) (active : centerColumn T=true) :
    ((∀ j, j≤d → centerColumn (T+j)=true) ∧ centerColumn (T+d+1)=false) ↔
      W51.ForcedRunClock.Exact (3*western T+2) d := by
  have clock := exact_clock state evolution T 0 T d (finite T) active
  simpa only [W51.ForcedRunClock.Run,drive,centerColumn,western,Nat.zero_add,Nat.add_assoc] using clock

theorem center_row_after_run (T d q : Nat) (active : centerColumn T=true)
    (row : western T=W51.ForcedRunJump.lift d q) :
    (∀ j, j≤d → centerColumn (T+j)=true) ∧ centerColumn (T+d+1)=false ∧
      ∀ j, state (T+(d+1)) (-((j+1 : Nat) : Int))=(W51.ForcedRunJump.burst d q).testBit j := by
  obtain ⟨run,full⟩ := next_white_row state evolution T 0 T d q (finite T) active row
  refine ⟨?_,?_,?_⟩
  · intro j hj
    simpa only [drive,Nat.zero_add,centerColumn] using run.1 j hj
  · simpa only [drive,Nat.zero_add,centerColumn,Nat.add_assoc] using run.2
  · intro j
    simpa only [west,Int.zero_sub] using full j

#print axioms center_clock
#print axioms center_row_after_run
end W51.SingletonBlackRun
