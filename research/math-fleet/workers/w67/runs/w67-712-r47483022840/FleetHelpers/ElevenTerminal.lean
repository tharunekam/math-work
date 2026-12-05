import FleetHelpers.ElevenTerminalCases
import FleetHelpers.RegistrationOrder10
import FleetHelpers.StageExtension

namespace FleetHelpers.ElevenTerminal
open FleetHelpers.LinkCases (Stage Relabel)
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies
open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem aligned (id : CaseID) : FleetHelpers.StageExtension.Aligned (stage id) := by
  cases id <;> decide +kernel

theorem no_outputs (id : CaseID) : (stage id).maps = [] := by cases id <;> rfl

theorem registered (id : CaseID) : Registered (stage id) := by
  apply FleetHelpers.RegistrationBasis.assemble
  · cases id <;> exact FleetHelpers.RegistrationBasis.Order10.certificate
  · rw [no_outputs]
    simp

/-- A tetrahedron-free family cannot have 103 triples when its ten-vertex
deletion is one of the twenty classified 75-edge representatives. -/
theorem no_family (id : CaseID) (H : Finset (Finset (Fin ((stage id).vertices+1))))
    (v : Fin ((stage id).vertices+1)) (π : Equiv.Perm (Fin (stage id).vertices))
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (base : relabel π (eraseVertex v H 3) = family (stage id).vertices (stage id).base)
    (card : (edgeLink v H).card = (stage id).need) : False := by
  obtain ⟨r,hr,_⟩ := FleetHelpers.StageExtension.classify_family (stage id) (aligned id)
    (registered id) (reject id) H v π hu hf base card
  rw [no_outputs] at hr
  exact List.not_mem_nil hr

def keys : List CaseID := [.c0,.c1,.c2,.c3,.c4,.c5,.c6,.c7,.c8,.c9,.c10,.c11,.c12,.c13,.c14,.c15,.c16,.c17,.c18,.c19]
def bases := keys.map (fun i => (stage i).base)

theorem no_ten_extension (id : CaseID) (H : Finset (Finset (Fin 11)))
    (v : Fin 11) (π : Equiv.Perm (Fin 10)) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (base : relabel π (eraseVertex v H 3) = family 10 (stage id).base)
    (card : (edgeLink v H).card = 28) : False := by
  cases id with
  | c0 => exact no_family .c0 H v π hu hf base card
  | c1 => exact no_family .c1 H v π hu hf base card
  | c2 => exact no_family .c2 H v π hu hf base card
  | c3 => exact no_family .c3 H v π hu hf base card
  | c4 => exact no_family .c4 H v π hu hf base card
  | c5 => exact no_family .c5 H v π hu hf base card
  | c6 => exact no_family .c6 H v π hu hf base card
  | c7 => exact no_family .c7 H v π hu hf base card
  | c8 => exact no_family .c8 H v π hu hf base card
  | c9 => exact no_family .c9 H v π hu hf base card
  | c10 => exact no_family .c10 H v π hu hf base card
  | c11 => exact no_family .c11 H v π hu hf base card
  | c12 => exact no_family .c12 H v π hu hf base card
  | c13 => exact no_family .c13 H v π hu hf base card
  | c14 => exact no_family .c14 H v π hu hf base card
  | c15 => exact no_family .c15 H v π hu hf base card
  | c16 => exact no_family .c16 H v π hu hf base card
  | c17 => exact no_family .c17 H v π hu hf base card
  | c18 => exact no_family .c18 H v π hu hf base card
  | c19 => exact no_family .c19 H v π hu hf base card

theorem no_ten_extension_of_mask {b : Nat} (hb : b ∈ bases) (H : Finset (Finset (Fin 11)))
    (v : Fin 11) (π : Equiv.Perm (Fin 10)) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (base : relabel π (eraseVertex v H 3) = family 10 b)
    (card : (edgeLink v H).card = 28) : False := by
  obtain ⟨id,_,rfl⟩ := List.mem_map.mp hb
  exact no_ten_extension id H v π hu hf base card

#print axioms no_ten_extension_of_mask
end FleetHelpers.ElevenTerminal
