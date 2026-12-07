import DenseObstruction
import FourCycle

namespace E19Density
open Finset

/-- A critical pair-covering eleven-point linear family with ranks two and three has
at most sixteen triples. At the extremal cardinality seventeen, the leave would be a
four-cycle. Its edges peel, then the triple containing a diagonal peels. -/
theorem critical_triples_le_sixteen (L S : Family) (lin : Linear L) (cover : Covers L)
    (rank : ∀ e ∈ L, e.card = 2 ∨ e.card = 3) (sub : S ⊆ L)
    (contains : ∀ e ∈ L, e.card = 3 → e ∈ S)
    (minimum : ∀ e ∈ S, 11 ≤ E19Critical.degree S e) :
    (layer L 3).card ≤ 16 := by
  classical
  have total := global_balance L lin cover rank
  let P := layer L 2
  have edges : ∀ e ∈ P, e.card = 2 := fun _ he => (Finset.mem_filter.mp he).2
  have even : ∀ v, Even (E19Seventeen.degree P v) := by
    intro v
    have localCount := local_balance L lin cover rank v
    refine ⟨5 - (atPoint (layer L 3) v).card,?_⟩
    change (atPoint (layer L 2) v).card = _
    omega
  by_contra! many
  have alternatives : P.card = 1 ∨ P.card = 4 := by dsimp [P]; omega
  obtain one | four := alternatives
  · obtain ⟨e,unique⟩ := Finset.card_eq_one.mp one
    have he : e ∈ P := by simp [unique]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by rw [edges e he]; decide)
    obtain ⟨k,evenDegree⟩ := even v
    have counted : P.filter (fun b => v ∈ b) = {e} := by
      rw [unique]
      ext b
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl,hv⟩
    have deg : E19Seventeen.degree P v = 1 := by
      change (P.filter fun b => v ∈ b).card = 1
      rw [counted,Finset.card_singleton]
    omega
  · obtain ⟨a,b,ab,ha,hb,missing⟩ := E19Seventeen.uncoveredDiagonal P four edges even
    have ends := E19Seventeen.endpointDegree P four edges even
    exact obstruction L S lin cover rank sub contains minimum ends a b ab ha hb missing

#print axioms critical_triples_le_sixteen
end E19Density

