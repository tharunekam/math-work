import QuadraticDivisor
import QuadraticMajority

/-! Each certified table match gives a positive Egyptian-fraction triple. -/

namespace SierpinskiMajority

theorem cover {k : ℕ} {g : Group} {a : ℕ × ℕ} (hg : g ∈ groups) (ha : a ∈ g.roots)
    (hclass : 278460*k+1 ≡ a.1 [MOD g.q]) :
    SierpinskiQuadraticDivisor.Solution (278460*k+1) := by
  have hv : valid g = true := List.all_eq_true.mp roots_and_trial_division g hg
  have rows : g.roots.all (fun u => decide (0<u.1 ∧ u.1<g.q ∧ 0<u.2 ∧
      278460%(5*u.2)=0 ∧ (g.q+1)%(5*u.2)=0 ∧ (u.1^2+5*u.2)%g.q=0)) = true := by
    simp only [valid,Bool.and_eq_true] at hv
    tauto
  obtain ⟨_,_,ht,hbase,hq,hr⟩ := of_decide_eq_true (List.all_eq_true.mp rows a ha)
  exact SierpinskiQuadraticDivisor.solve_registered_progression ht
    (Nat.dvd_of_mod_eq_zero hbase) (Nat.dvd_of_mod_eq_zero hq) hr hclass

end SierpinskiMajority
