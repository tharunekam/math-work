import GraphEvenFactor
import MissingTail

/-! An exact order-spectrum characterization for quadrilateral-free regular graphs. -/
namespace Ramsey552.GraphOrderTail
open SimpleGraph

noncomputable def possible (n k : Nat) : Prop := by
  classical
  exact ∃ G : SimpleGraph (Fin n), ¬(cycleGraph 4).IsContained G ∧ ∀v,G.degree v=k

theorem descend (n k j : Nat) (evenK : k%2=0) (evenJ : j%2=0) (le : k≤j) :
    possible n j → possible n k := by
  classical
  rintro ⟨G,free,degree⟩
  obtain ⟨F,sub,regular⟩ := GraphEvenFactor.descent G j k evenJ evenK le degree
  exact ⟨F,fun bad => free (bad.trans (IsContained.of_le sub)),fun v => regular v⟩

/-- For actual finite graphs the prescribed two-square obstruction is equivalent, pointwise
in c and K, to a missing order anywhere above the lower square. -/
theorem forbidden_orders (c K : Nat) :
    (∃ k, K≤k ∧ k%2=0 ∧ ∃ n, (k+c+1)^2≤n ∧ n<(k+c+3)^2 ∧ ¬possible n k) ↔
    (∃ k, K≤k ∧ k%2=0 ∧ ∃ n, (k+c+1)^2≤n ∧ ¬possible n k) :=
  MissingTail.exact_tail possible descend c K

#print axioms descend
#print axioms forbidden_orders
end Ramsey552.GraphOrderTail
