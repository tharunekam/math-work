import Pure183

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace W117Shape8062
open W117Pure183

def seed : List Nat := [1,3,4,9,10,12,27,28,30,34,39]
private def data : List Nat := [0x12290ef076e19823791bc8a429123791e08de19808a0ef00de3bc12801b41d45bd17100dc050170,0x118201c0a2c45b17e8ef0cf808b2df11e08a467c045849c0a02fd12d0ef05fa07022e87d011c478,0x107511bca0c06d2378c108de0780de91bc3984520de84944ce2fd18206f48a42fd23786f44ce45d,0x11338c108de0701db87d028c4780cc11bc62447828481bca1219823786604ea19803781b84a006d,0x123791480a45301280148a6012203d8ef07761a21820c10a123311338c1060846f0de91485fa1bd,0x103591bc2120780e10248a0c0750ee823c2125be08496f88ba51628300fcb7c1dd09a8ca4778516,0x11f484240f03bc0e404d463e1092830c7c2125060ee96e812446f3930fa463e09203794c0238109,0x10480688a0246f23780fc8ba3320f70eec7763e804881ec0ee50922900fc48a3e91dd8424a5648f,0x12df09e04a03bc01f89e80ee2fd2df094037446f2378940b7c3bc28480fca025be122916c386250,0x223613d0bf41200772df11bc38007722d87740e01a212806e88de46f]
private theorem inside : ∀ x ∈ seed, x < 183 := by
  intro x hx
  simp only [seed, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private theorem computation : visit 31 (assumeRed seed) data = some [] := by decide +kernel
theorem excluded : PatternExcluded seed := numeric_excludes seed inside data computation

end W117Shape8062
#print axioms W117Shape8062.excluded
