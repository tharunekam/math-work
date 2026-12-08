module
public import CyclicColoring
import all CyclicColoring

public section
namespace E19TwelveColors
open E19Cyclic

/-- Twelve pair-lines through an uncovered point force twelve distinct colors. -/
theorem lower_bound {B : Type} (sites : B → Fin 13 → Prop)
    (hole : ∀ b, ¬sites b (Fin.last 12)) {k : Nat} (paint : Line B → Fin k)
    (proper : ∀ l m, valid sites l → valid sites m → ∀ v, through sites v l →
      through sites v m → paint l = paint m → l = m) : 12 ≤ k := by
  let spoke (i : Fin 12) : Line B := .pair i.castSucc (Fin.last 12)
  have good (i : Fin 12) : valid sites (spoke i) := by
    refine ⟨?_,?_⟩
    · exact i.isLt
    · rintro ⟨b,_,atHole⟩
      exact hole b atHole
  have atHub (i : Fin 12) : through sites (Fin.last 12) (spoke i) := Or.inr rfl
  let f (i : Fin 12) := paint (spoke i)
  have inject {i j : Fin 12} (e : f i = f j) : i = j := by
    have pairs := proper (spoke i) (spoke j) (good i) (good j) (Fin.last 12) (atHub i) (atHub j) e
    exact Fin.castSucc_inj.mp (Line.pair.inj pairs).1
  have distinct : ((List.finRange 12).map f).Nodup :=
    List.pairwise_map.mpr <| (List.nodup_finRange 12).imp fun different e => different (inject e)
  have sub : (List.finRange 12).map f ⊆ List.finRange k := by
    intro i _
    simp
  simpa using distinct.length_le_of_subset sub

#print axioms lower_bound
end E19TwelveColors
