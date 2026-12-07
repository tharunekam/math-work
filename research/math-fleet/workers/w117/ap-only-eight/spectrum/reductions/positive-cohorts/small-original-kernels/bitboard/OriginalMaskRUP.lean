import HistoricalRUPBase
import MaskRUP

namespace W117OriginalMask
open W117MaskRUP Green17Bridge W117HistoricalRUP

theorem pack_models (f : Nat → Bool) (c : CNF.Clause Nat) :
    Models f (pack c) ↔ c.eval f = true := by
  constructor
  · intro h
    apply List.any_eq_true.mpr
    apply Classical.byContradiction
    intro no
    apply h
    apply (pack_iff f c).mpr
    intro l hl same
    exact no ⟨l,hl,by simp [same]⟩
  · intro yes falsebits
    obtain ⟨l,hl,same⟩ := List.any_eq_true.mp yes
    exact (pack_iff f c).mp falsebits l hl (beq_iff_eq.mp same)

theorem from_sources (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (origins : List Origin) (valid : origins.all Origin.valid = true)
    (db : Array Row) (binding : db = (origins.map fun o => pack o.clause).toArray)
    (steps : List W117MaskRUP.Step) (ok : additions db steps = true) :
    ∀ s ∈ steps, Models f s.1 := by
  apply additions_sound f db _ steps ok
  intro c hc
  have m : c ∈ origins.map (fun o => pack o.clause) := by simpa [binding] using hc
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp m
  exact (pack_models f o.clause).mpr (originModels f hf o (List.all_eq_true.mp valid o ho))

theorem to_signed_guard (f : Nat → Bool) (guard : Green17Bridge.RUP.Clause)
    (obstruction : Models f (pack (negGuard guard))) : Blocked f guard :=
  blocked_of_negGuard f guard ((pack_models f (negGuard guard)).mp obstruction)

end W117OriginalMask
#print axioms W117OriginalMask.from_sources
#print axioms W117OriginalMask.to_signed_guard

