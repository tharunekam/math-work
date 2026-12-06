import W51ForcedPhysicalRunPair

/-! At the white-black eastern reset, the following white run ends
at the first mismatch with a fixed westward row. The template is the
western restriction of the distance-two white case in the sponsor's
RunReadoutFactors and Condrey's constant-trace description. -/
namespace W51.WhiteResetTemplate

open W51.ForcedHalf W51.ForcedPacked W51.PhysicalBlackRun W51.PhysicalRunPair W51.ForcedRunClock W51.InitialValuation

private def altern (j : Nat) := !(alternating j)
private theorem period_two (j : Nat) : altern (j+2)=altern j := by
  change (!(!(!(alternating j))))=(!(alternating j))
  cases alternating j <;> rfl

def pattern : Nat → Bool
  | 0 => false
  | 1 => true
  | j+2 => altern j

private def model : Nat → Nat → Bool
  | 0 => pattern
  | _+1 => altern

private theorem physical_model : W51.ForcedHalf.Evolves (fun _ => false) model := by
  constructor
  · intro t
    cases t <;> rfl
  · intro t j
    cases t with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ k =>
          change altern (k+2+1)=xor (altern (k+2)) (altern (k+1) || altern k)
          have shift (i : Nat) : altern (i+1)= !(altern i) := rfl
          rw [shift (k+2),period_two,shift]
          cases altern k <;> rfl
    | succ t =>
      change altern (j+1)=xor (altern (j+2)) (altern (j+1) || altern j)
      rw [period_two,show altern (j+1)= !(altern j) from rfl]
      cases altern j <;> rfl

private theorem restart (n j : Nat) :
    rows (fun _ => false) n (j+1)=rows (fun _ => false) (tick false n) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (tick false) ih

private theorem residual_order (n k : Nat) (matchBits : First (fun i => n.testBit i) pattern (k+1)) :
    Exact (3*tick false n+1) k := by
  have separated := first_observation (W51.ForcedPacked.physical (fun _ => false) n) physical_model (k+1) 0 matchBits
  have shifted (j : Nat) : cells (fun _ => false) (tick false n) j 0=cells (fun _ => false) n (0+(j+1)) 0 := by
    rw [Nat.zero_add]
    exact congrArg (fun x : Nat => x.testBit 0) (restart n j).symm
  refine ⟨(monochrome_iff true (tick false n) k).mp ?_,?_⟩
  · intro j small
    rw [shifted]
    have prior := separated.1 (j+1) (by omega)
    exact prior.trans (by rw [Nat.zero_add])
  · intro extend
    have same := (monochrome_iff true (tick false n) (k+1)).mpr extend k (by omega)
    apply separated.2
    rw [←shifted]
    exact same.trans (by rw [Nat.zero_add])

private theorem even_altern (j : Nat) : altern (2*j)=true := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,period_two,ih]

private theorem first_exists (n : Nat) : ∃ k, First (fun j => n.testBit j) pattern k := by
  have bound : n<2^(2*n+2) := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=n))
    (Nat.pow_le_pow_of_le (by decide) (by omega))
  have diff : n.testBit (2*n+2)≠pattern (2*n+2) := by
    rw [Nat.testBit_lt_two_pow bound,pattern,even_altern]
    decide
  obtain ⟨k,_,h⟩ := first_of_mismatch (fun j => n.testBit j) pattern (2*n+2) diff
  exact ⟨k,h⟩

private theorem unique (s : Nat → Int → Bool) (T : Nat) (c : Int) (a b : Nat)
    (left : WhiteRun s T c a) (right : WhiteRun s T c b) : a=b := by
  by_cases lt : a<b
  · have one := left.2
    rw [right.1 (a+1) (by omega)] at one
    contradiction
  · by_cases gt : b<a
    · have one := right.2
      rw [left.1 (b+1) (by omega)] at one
      contradiction
    · omega

theorem white_iff_first (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (n k : Nat) (init : ∀ j, west s T c 0 j=n.testBit j)
    (white : s T c=false) (right : s T (c+1)=false) (two : s T (c+2)=true) :
    WhiteRun s T c k ↔ First (fun j => n.testBit j) pattern k := by
  have casesRun := white_by_pair s ev T c n init white right two
  have realize (i : Nat) (first : First (fun j => n.testBit j) pattern i) : WhiteRun s T c i := by
    cases i with
    | zero =>
      apply casesRun.1
      have ne : n.testBit 0≠false := first.2
      cases n.testBit 0 <;> simp_all
    | succ i =>
      exact casesRun.2 (first.1 0 (by omega)) i (residual_order n i first)
  constructor
  · intro actual
    obtain ⟨i,first⟩ := first_exists n
    exact (unique s T c i k (realize i first) actual) ▸ first
  · exact realize k

#print axioms white_iff_first
end W51.WhiteResetTemplate
