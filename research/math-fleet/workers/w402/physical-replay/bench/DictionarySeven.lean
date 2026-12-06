import PathHints
namespace W402.EndpointSample.DictionarySeven
open W402.EndpointMasks
private def entry : Nat → PathEntry
  | 0 => ⟨5, 9, 3, 0x200008400000000000000000⟩
  | 1 => ⟨9, 10, 3, 0x4000008400000000000000000⟩
  | 2 => ⟨9, 11, 3, 0x2000002200000000000000000000000⟩
  | 3 => ⟨9, 12, 3, 0x10000008400000000000000000⟩
  | 4 => ⟨9, 13, 3, 0x20000000000000000000000000000000006000000000000000000000000⟩
  | 5 => ⟨9, 14, 7, 0x10000000000000000040000000000100002100006000000000000000000000000⟩
  | 6 => ⟨9, 15, 7, 0x2000000000000000020000000000040000000000100000100002200000000000000000000000⟩
  | 7 => ⟨9, 16, 7, 0x40000000000000000040000000000100002100006000000000000000000000000⟩
  | 8 => ⟨9, 17, 7, 0x8000000000000000020000000000040000000000100000100002200000000000000000000000⟩
  | _ => ⟨0,0,0,0⟩
private def tail : Nat → List Nat
  | 0 => [4, 3, 9]
  | 1 => [3, 4, 10]
  | 2 => [4, 5, 11]
  | 3 => [3, 4, 12]
  | 4 => [4, 10, 13]
  | 5 => [4, 10, 8, 6, 5, 11, 14]
  | 6 => [4, 5, 6, 8, 10, 13, 15]
  | 7 => [4, 10, 8, 6, 5, 11, 16]
  | 8 => [4, 5, 6, 8, 10, 13, 17]
  | _ => []
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem paths : (List.range 9).all (fun i => (entry i).checked 22 (tail i)) = true := by decide +kernel
theorem closed : blockedBy entry (List.range 9) 0xa000000000050000020000000000040000400000100002100016200008400008800050000084 9 = 261152 := by decide +kernel
end W402.EndpointSample.DictionarySeven
#print axioms W402.EndpointSample.DictionarySeven.paths
#print axioms W402.EndpointSample.DictionarySeven.closed
