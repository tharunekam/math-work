module

prelude
public import FiniteAvoidance
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
import Init.ByCases

@[expose] public section
namespace A154258.Multiplicity.Core

/-- Retaining a fixed fraction of the distinct inputs forces every retained
input to be at least a fixed fraction of the old list length. -/
theorem discard_small_inputs (ns : List Nat) (hu : ns.Nodup) (hn : 0<ns.length) :
    ∃ out : List Nat, out.Nodup ∧ ns.length≤4*out.length ∧
      ∀ n ∈ out, n∈ns ∧ ns.length<4*(n+1) := by
  let b := ns.length/4
  have hit : b+(List.range b).length < ns.length := by simp only [List.length_range]; dsimp [b]; omega
  obtain ⟨ys,hy,huniq,valid⟩ := avoid_finitely_many id (List.range b) ns b
    (by simpa using hu) hit
  refine ⟨ys,by simpa using huniq,by dsimp [b] at hy; omega,?_⟩
  intro n hn'
  obtain ⟨hm,hmiss⟩ := valid n hn'
  change n ∉ List.range b at hmiss
  have hlow : b≤n := by
    by_cases h : n<b
    · exact False.elim (hmiss (List.mem_range.mpr h))
    · omega
  exact ⟨hm,by dsimp [b] at hlow; omega⟩

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.discard_small_inputs
