import W51ForcedConsecutiveRunResidue

/-! For each of the eight shorter black lengths, two actual finite
initial configurations agree on the center and its entire western
half but give different subsequent white durations. -/
namespace W51.ConsecutiveRunSharpness

open W51.PhysicalRunPair W51.PhysicalBlackRun

private def seed (n e : Nat) (x : Int) : Bool :=
  if x<0 then n.testBit ((-x-1).toNat) else
  if x=0 then true else if x≤12 then e.testBit (12-x.toNat) else false

private def path (n e : Nat) : Nat → Int → Bool
  | 0,x => seed n e x
  | t+1,x => xor (path n e t (x-1)) (path n e t x || path n e t (x+1))

private theorem evolves (n e : Nat) : W51.SevenHistory.Evolves (path n e) := fun _ _ => rfl

private theorem before (n e j : Nat) : west (path n e) 0 0 0 j=n.testBit j := by
  change seed n e (0-((j+1 : Nat) : Int))=n.testBit j
  unfold seed
  rw [if_pos (by omega)]
  congr 1
  omega

private def row : Nat → Nat
  | 1 => 1
  | 2 => 0
  | 3 => 6
  | 4 => 2
  | 5 => 26
  | 6 => 10
  | 7 => 106
  | 8 => 42
  | _ => 0

private def east : Nat → Nat
  | 1 => 1024
  | 2 => 2560
  | 3 => 256
  | 4 => 256
  | 5 => 256
  | 6 => 2592
  | 7 => 832
  | 8 => 2592
  | _ => 0

private def firstWhite : Nat → Nat
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 2
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | _ => 0

private def secondWhite : Nat → Nat
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 0
  | 8 => 0
  | _ => 0

private def Result (r n e k : Nat) : Prop :=
  (∀ j : Fin r, path n e j.val 0=true) ∧
  (∀ j : Fin (k+1), path n e (r+j.val) 0=false) ∧ path n e (r+(k+1)) 0=true

private instance (r n e k : Nat) : Decidable (Result r n e k) := by
  unfold Result
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ i : Fin 8,
    let r := i.val+1
    Result r (row r) 0 (firstWhite r) ∧
    Result r (row r) (east r) (secondWhite r) ∧ firstWhite r≠secondWhite r := by
  decide +kernel

private theorem interpret (r n e k : Nat) (result : Result r n e k) :
    W51.BlackWave.EndRun (path n e) 0 r 0 ∧ WhiteRun (path n e) r 0 k := by
  constructor
  · refine ⟨fun t _ hi => result.1 ⟨t,by omega⟩,?_⟩
    simpa only [Nat.zero_add,Nat.add_zero] using result.2.1 ⟨0,by omega⟩
  · exact ⟨fun j small => result.2.1 ⟨j,by omega⟩,result.2.2⟩

/-- Nine is the least positive black-run length at which the western
row always determines the length of the next white run independently
of the east. Here are counterexamples at each smaller length. -/
theorem all_short_lengths (r : Nat) (pos : 0<r) (short : r≤8) :
    ∃ (s u : Nat → Int → Bool) (n k l : Nat), W51.SevenHistory.Evolves s ∧ W51.SevenHistory.Evolves u ∧
      (∀ j, west s 0 0 0 j=n.testBit j ∧ west u 0 0 0 j=n.testBit j) ∧
      W51.BlackWave.EndRun s 0 r 0 ∧ W51.BlackWave.EndRun u 0 r 0 ∧
      WhiteRun s r 0 k ∧ WhiteRun u r 0 l ∧ k≠l := by
  have data := table ⟨r-1,by omega⟩
  change Result (r-1+1) (row (r-1+1)) 0 (firstWhite (r-1+1)) ∧ _ at data
  rw [show r-1+1=r by omega] at data
  obtain ⟨left,right,diff⟩ := data
  have one := interpret _ _ _ _ left
  have two := interpret _ _ _ _ right
  exact ⟨path (row r) 0,path (row r) (east r),row r,firstWhite r,secondWhite r,evolves _ _,evolves _ _,
    fun j => ⟨before _ _ j,before _ _ j⟩,one.1,two.1,one.2,two.2,diff⟩

#print axioms all_short_lengths
end W51.ConsecutiveRunSharpness
