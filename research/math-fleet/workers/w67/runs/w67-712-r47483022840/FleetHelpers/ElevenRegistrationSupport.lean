import FleetHelpers.ElevenBroadData
import FleetHelpers.RegistrationBasis
import FleetHelpers.StageExtension

namespace FleetHelpers.ElevenBroadCases
theorem every_nil {α : Type*} {P : α → Prop} : ∀ a ∈ ([] : List α), P a := by simp
theorem every_cons {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (head : P a) (tail : ∀ b ∈ l, P b) : ∀ b ∈ a :: l, P b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact head
  · exact tail b hb
end FleetHelpers.ElevenBroadCases
