import EndpointPlacement
import PreorderGraph

namespace W402.GrowthProgram.Unseeded

/-- The two distinguished vertices can be named before adding any edge. -/
def pair := Board.mk 2 0

def placement {V : Type u} (edge : V → V → Prop) {a b : V} (distinct : a ≠ b) :
    Placement edge a b pair := by
  let name := fun i : Nat => if i = 0 then a else b
  refine ⟨name, ?_, rfl, rfl, by decide, by decide, ?_⟩
  · intro i j hi hj equal
    change i < 2 at hi
    change j < 2 at hj
    by_cases iz : i = 0
    · subst i
      by_cases jz : j = 0
      · exact jz.symm
      · exact (distinct (by simpa only [name, if_pos rfl, if_neg jz] using equal)).elim
    · by_cases jz : j = 0
      · subst j
        exact (distinct (by simpa only [name, if_neg iz, if_pos rfl] using equal.symm)).elim
      · omega
  · intro i j _ _ present
    simp [pair, adjacent] at present

/-- A checked tree rooted at the marked pair contradicts every realization that
can follow an extant child of each checked instruction. -/
theorem eliminate {V : Type u} (edge : V → V → Prop) {a b : V} (distinct : a ≠ b)
    (step : Board → Nat → Option (List Board × Nat))
    (cover : ∀ board cursor next offset, step board cursor = some (next,offset) →
      Nonempty (Placement edge a b board) → ∃ child ∈ next, Nonempty (Placement edge a b child))
    {fuel finish : Nat} (verified : W402.PreorderGraph.check step fuel pair 0 = some finish) : False :=
  W402.PreorderGraph.check_sound step (fun board => Nonempty (Placement edge a b board))
    cover fuel pair 0 finish verified ⟨placement edge distinct⟩

end W402.GrowthProgram.Unseeded
#print axioms W402.GrowthProgram.Unseeded.placement
#print axioms W402.GrowthProgram.Unseeded.eliminate
