import Pure183

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace W117Shape4095
open W117Pure183

def seed : List Nat := [0,1,3,4,9,10,12,13,27,28,30,34]
private def data : List Nat := [0x1189142433006d07502500de45217e91e027219809382100de06e07516f431e45d17100c82e0028,0x123c11bc3304780cc11bc1083bc0378bf4b7a18f13d81e08de50923791bc0e40ea2849424386478,0x123c0660a1206f07511bc24e05004581bc7780ea22911e03e8146237914876e3bc0cc0a4422846f,0x12de822c1d408b23783a88b646f28b03a80a407228491bc8a41bd17e8edc3e84780a311bc624198,0x104581b831e45518206600dc508045863c0dc05203683a88a41bd2de94246541db0e0022c8de46f,0x10ef0eec344304284099c0dc30417e899c0dc5091280930a2c06d237914812606e0490c1037a304,0x103f01ec0ee1ee17e94248a41e601f8cc02020520d101b4a2c45d122845407e077229024c124052,0x104901b811e12108a823c5fa03f04986885fa3b714887d03be1cc04586e810850801f91bc66607e,0x11de01dc2141c004686884a01ba23791bc26c07f1280ef007e5092df091422a06e0d10688124508,0x96f8b7a46f29596f411a1a201f87000ee27a0f40bf4b7c46f]
private theorem inside : ∀ x ∈ seed, x < 183 := by
  intro x hx
  simp only [seed, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private theorem computation : visit 31 (assumeRed seed) data = some [] := by decide +kernel
theorem excluded : PatternExcluded seed := numeric_excludes seed inside data computation

end W117Shape4095
#print axioms W117Shape4095.excluded
