import MemoGraph
import MemoInvariant

namespace W402.MemoGraph
open W402.GrowthProgram W402.MemoProof

theorem impossible_on {V : Type u} {edge : V → V → Prop} {a b : V}
    (depth : Nat) (retain : Nat → Bool)
    (decode : Board → Nat → Nat → Option (Action Board (Nat → Nat) × Nat))
    (invariant : Board → Prop)
    (preserved : ∀ g i k ys after, invariant g →
      decode g i k = some (.split ys,after) → ∀ child ∈ ys, invariant child)
    (cover : ∀ g i k ys after, invariant g →
      decode g i k = some (.split ys,after) →
      Nonempty (Placement edge a b g) → ∃ child ∈ ys, Nonempty (Placement edge a b child))
    (fuel : Nat) (root : Board) (final : State Board) (valid : invariant root)
    (checked : (program depth retain decode).visit fuel root ⟨0,0,.empty⟩ = some final) :
    ¬ Nonempty (Placement edge a b root) := by
  have transfer (old next : Board) (image : Nat → Nat) (accepted : validCopy old next image = true)
      (live : Nonempty (Placement edge a b next)) : Nonempty (Placement edge a b old) := by
    obtain ⟨p⟩ := live
    exact ⟨p.ofCopy image accepted⟩
  exact ((program depth retain decode).visit_sound_on (fun g => Nonempty (Placement edge a b g))
    invariant preserved cover transfer fuel root ⟨0,0,.empty⟩ final valid trivial checked).2

end W402.MemoGraph
#print axioms W402.MemoGraph.impossible_on
