import EndpointProgram

/-! Decode a pre-order growth program. Each branch records only the labels of its children and their offsets. -/

namespace W402.GrowthProgram

private def childOffset (byte : Nat → Nat) (stride first target : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | count+1, entry =>
    if byte entry = target then
      first + byte (entry+1) + (if stride = 3 then 256 * byte (entry+2) else 0)
    else
      childOffset byte stride first target count (entry+stride)

def streamInstruction (byte : Nat → Nat) (pc : Nat) : Instruction :=
  if pc = 0 then .invalid else
    let header := byte pc
    let pivot := header / 8
    match header % 8 with
    | 0 => .high pivot (byte (pc+1))
    | 2 => .shortage pivot
    | 3 => .forced pivot (byte (pc+1)) (pc+2)
    | 4 => .fresh pivot (pc+1)
    | 5 | 6 =>
      let code := byte (pc+1)
      let count := code % 32
      let stride := 2 + code / 32
      let start := pc+2
      let first := start+stride*count
      let child := fun target => childOffset byte stride first target count start
      if header % 8 = 5 then .named pivot child else .branch pivot child
    | _ => .invalid

theorem checked_stream_impossible {bound : Nat} {minimal : Bool} {allow : Allow}
    {realizes : Board → Prop} (rules : RealizationRules bound minimal allow realizes)
    (byte : Nat → Nat) (fuel : Nat) (board : Board) (pc : Nat)
    (passed : check bound minimal allow (streamInstruction byte) fuel board pc = true) : ¬ realizes board :=
  check_sound _ _ _ _ _ rules _ _ _ passed

end W402.GrowthProgram

#print axioms W402.GrowthProgram.checked_stream_impossible
