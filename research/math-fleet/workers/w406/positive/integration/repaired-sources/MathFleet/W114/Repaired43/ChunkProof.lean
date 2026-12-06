import MathFleet.W114.Repaired43.ZeroThree

/-! Compose independently verified chunks of the zero-three certificate. -/
namespace MathFleet.W114.Repaired43.ZeroThree

abbrev StateValid (s : State) : Prop := Valid s.1 s.2.1 s.2.2.1 s.2.2.2

structure Accepted where
  state : State
  proof : StateValid state

theorem verifyChunk (s : State) (cuts : List Accepted) (cert : Cert)
    (checked : checkTree (cuts.map Accepted.state) s.1 s.2.1 s.2.2.1 s.2.2.2 cert = true) :
    StateValid s := by
  apply checkTree_sound (cuts := cuts.map Accepted.state) ?_ cert _ _ _ _ checked
  intro t ht
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
  exact p.proof

end MathFleet.W114.Repaired43.ZeroThree
