import Recover101
import Power101

/-! A degree-eight graph on 101 vertices cannot have its zero-codegree leave
equal to the 22nd power of an ordinary 101-cycle. -/
namespace Ramsey552.Graph101
open EdgePentagons RegularOrders Power101

theorem degree_bound {k : Nat} (G : Graph (Fin 101)) (reg : Degree G k) (power : Power22 G) : k≤2 := by
  have bit : CycleTransport.Binary (table G) := by
    intro x y;unfold table CyclicDegree.table;split <;> simp
  exact CyclicDegree.degree_bound (by decide) (by decide) G reg
    (Recover101.wave (table G) (periodic G) bit (commutation G reg power))

theorem degree_eight (G : Graph (Fin 101)) (reg : Degree G 8) : ¬Power22 G := by
  intro power
  have contradiction := degree_bound G reg power
  omega

#print axioms degree_bound
#print axioms degree_eight
end Ramsey552.Graph101
