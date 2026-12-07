import VertexAtlas
import StarBatch
import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace EFL11.Cyclic.Vertex
open E19Enum
abbrev transition_obligation := ∀ {n a q : Nat} {B : State}, n<10 →
  (E19Star.Data.table n)[a]? = some B → E19Star.IsMatching q → E19Star.admissible n B q = true →
  ∃ (p : List Nat) (k : Nat), permutationOK p = true ∧ E19Star.Data.fixesTail n p = true ∧
    (E19Star.Data.table (n+1))[k]? = some (orderedImage p (E19Star.extend n B q))
abbrev final_obligation := ∀ {a q : Nat} {B : State}, (E19Star.Data.table 10)[a]? = some B →
  E19Star.IsMatching q → E19Star.admissible 10 B q = true →
  hasPalette (EFL11.PaletteCheck.decodeState (E19Star.extend 10 B q))

theorem coloring_from_atlas (step : transition_obligation) (top : final_obligation)
    (P : Family) (packed : packing P) : hasPalette P := by
  let row (n a : Nat) (B : State) := (E19Star.Data.table n)[a]? = some B
  apply finite_vertex_atlas row _ _ _ P packed
  · decide +kernel
  · intro n hn a B present q matching fit
    obtain ⟨labels,k,perm,fix,next⟩ := step hn present matching fit
    refine ⟨labels,k,perm,?_,next⟩
    intro x above
    have h := List.all_eq_true.mp fix x.val (List.mem_range.mpr x.isLt)
    simpa [show ¬x.val≤n by omega] using h
  · intro a B present q matching fit
    exact top present matching fit

theorem registered_coloring_from_atlas (step : transition_obligation) (top : final_obligation) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro L low linear _cover _critical _large _triples rank _matching
  apply palette_completes L low linear
  exact coloring_from_atlas step top _ (extracted_packing L linear rank)

#print axioms registered_coloring_from_atlas
end EFL11.Cyclic.Vertex
