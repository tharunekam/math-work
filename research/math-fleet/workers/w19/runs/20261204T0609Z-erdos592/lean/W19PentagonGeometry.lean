/- SPDX-License-Identifier: Apache-2.0 -/
import W19SmallRamsey
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-! A closed walk of length five in a triangle-free simple graph is an
induced 5-cycle. The embedding fixes the prescribed edge and opposite point. -/
namespace W19PentagonGeometry
universe u
variable {V : Type u} (g : SimpleGraph V)

private def points (a b c d e : V) : Fin 5 → V
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

theorem closed_walk (free : g.CliqueFree 3) {a b c d e : V}
    (ab : g.Adj a b) (bc : g.Adj b c) (cd : g.Adj c d)
    (de : g.Adj d e) (ea : g.Adj e a) :
    ∃ f : (SimpleGraph.cycleGraph 5) ↪g g, f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧ f 4 = e := by
  have chord {x y z : V} (hxy : g.Adj x y) (hyz : g.Adj y z) : ¬g.Adj x z :=
    fun h => g.isIndepSet_neighborSet_of_triangleFree free y hxy.symm hyz h.ne h
  have apart {x y z t : V} (hxy : g.Adj x y) (hyz : g.Adj y z) (hzt : g.Adj z t) :
      x ≠ t := by
    rintro rfl
    exact chord hxy hyz hzt.symm
  let f := points a b c d e
  have inject : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exfalso
      first
      | exact ab.ne eq | exact bc.ne eq | exact cd.ne eq | exact de.ne eq | exact ea.ne eq
      | exact ab.ne eq.symm | exact bc.ne eq.symm | exact cd.ne eq.symm
      | exact de.ne eq.symm | exact ea.ne eq.symm
      | exact apart ab bc cd eq | exact apart bc cd de eq | exact apart cd de ea eq
      | exact apart de ea ab eq | exact apart ea ab bc eq
      | exact apart ab bc cd eq.symm | exact apart bc cd de eq.symm
      | exact apart cd de ea eq.symm | exact apart de ea ab eq.symm | exact apart ea ab bc eq.symm
  have edge (i j : Fin 5) : g.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
    fin_cases i <;> fin_cases j <;> first
    | apply iff_of_true _ (by decide)
      first | exact ab | exact bc | exact cd | exact de | exact ea
            | exact ab.symm | exact bc.symm | exact cd.symm | exact de.symm | exact ea.symm
    | apply iff_of_false _ (by decide)
      first | exact g.loopless.irrefl _
            | exact chord ab bc | exact chord bc cd | exact chord cd de | exact chord de ea
            | exact chord ea ab
            | exact chord bc.symm ab.symm | exact chord cd.symm bc.symm
            | exact chord de.symm cd.symm | exact chord ea.symm de.symm
            | exact chord ab.symm ea.symm
  exact ⟨⟨⟨f,inject⟩,edge _ _⟩,rfl,rfl,rfl,rfl,rfl⟩

end W19PentagonGeometry
