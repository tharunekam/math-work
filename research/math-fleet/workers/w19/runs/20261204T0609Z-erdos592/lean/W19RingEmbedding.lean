/- SPDX-License-Identifier: Apache-2.0 -/
import W19WagnerTemplates
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases

namespace W19PentagonRing

def c (i : Fin 5) : Fin 17 := ⟨2+i.val,by omega⟩
def x (i : Fin 5) : Fin 17 := ⟨7+i.val,by omega⟩
def z (i : Fin 5) : Fin 17 := ⟨12+i.val,by omega⟩

theorem triangle {G : SimpleGraph (Fin 17)} (free : G.CliqueFree 3) {i j k : Fin 17}
    (a : G.Adj i j) (b : G.Adj i k) (d : G.Adj j k) : False :=
  G.isIndepSet_neighborSet_of_triangleFree free i a b d.ne d

theorem hexOf (G : SimpleGraph (Fin 17)) (f : Fin 6 → Fin 17)
    (inj : ∀ i j,f i=f j → i=j)
    (e01 : G.Adj (f 0) (f 1)) (e12 : G.Adj (f 1) (f 2)) (e23 : G.Adj (f 2) (f 3))
    (e34 : G.Adj (f 3) (f 4)) (e45 : G.Adj (f 4) (f 5)) (e50 : G.Adj (f 5) (f 0))
    (n02 : ¬G.Adj (f 0) (f 2)) (n03 : ¬G.Adj (f 0) (f 3)) (n04 : ¬G.Adj (f 0) (f 4))
    (n13 : ¬G.Adj (f 1) (f 3)) (n14 : ¬G.Adj (f 1) (f 4)) (n15 : ¬G.Adj (f 1) (f 5))
    (n24 : ¬G.Adj (f 2) (f 4)) (n25 : ¬G.Adj (f 2) (f 5)) (n35 : ¬G.Adj (f 3) (f 5)) :
    Nonempty ((SimpleGraph.cycleGraph 6) ↪g G) := by
  have rel (i j : Fin 6) : G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 6).Adj i j := by
    fin_cases i <;> fin_cases j <;> first
    | apply iff_of_true _ (by decide)
      first | assumption | apply SimpleGraph.Adj.symm; assumption
    | apply iff_of_false _ (by decide)
      first | assumption | exact G.loopless.irrefl _ | intro h; exact absurd h.symm (by assumption)
  exact ⟨⟨⟨f,fun {i j}=>inj i j⟩,fun {i j}=>rel i j⟩⟩

end W19PentagonRing
