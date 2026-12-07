import KernelStep
namespace E19Enum.DirectCells

def pointOrder (code : Nat) : List Nat :=
  (List.range 11).map fun v => code / 11^v % 11

def verifyRow (next : Array State) (s : State) (witness : Array Nat) : Bool :=
  let used := occupied s
  (List.range 165).all fun i =>
    (used &&& pairMask i != 0) ||
      let token := witness[i]?.getD 0
      KernelStep.explicitMatch next (i::s) (pointOrder (token/16384)) (token%16384)

theorem verifyRow_sound {next : Array State} {s : State} {witness : Array Nat}
    (h : verifyRow next s witness = true) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (row : Nat), permutationOK p = true ∧
      next[row]? = some (orderedImage p (i::s)) := by
  have hv := valid
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have item := List.all_eq_true.mp h i (List.mem_range.mpr hv.1)
  let token := witness[i]?.getD 0
  have cert : KernelStep.explicitMatch next (i::s) (pointOrder (token/16384)) (token%16384) = true := by
    simpa [hv.2,token] using item
  exact ⟨_,_,KernelStep.explicitMatch_sound cert⟩
#print axioms verifyRow_sound
end E19Enum.DirectCells
