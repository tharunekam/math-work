module
public import FiniteConnectedHost
public import TightEquitableHost
public import SmallUpperPairExclusion
@[expose] public section
namespace Erdos552.ExteriorGraph
open QuotientSpectrum
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- After the principal gap and the upper row are excluded, exactly four
parameter choices survive the exterior Cauchy and two-walk inequalities. -/
def LowerRow (q p : Nat) : Prop :=
  (q=6 ∧ p=12) ∨ (q=8 ∧ p=20) ∨ (q=10 ∧ p=30) ∨ (q=12 ∧ p=42)
instance (q p) : Decidable (LowerRow q p) := by unfold LowerRow; infer_instance

private theorem table : ∀ i : Fin 6, ∀ j : Fin 75,
    let q:=6+2*i.val
    let p:=j.val
    let h:=q*q+q+1
    h<4*p → 4*p-h≤q+4 → 4*p-h≠q+3 →
    ∀ n : Fin 106, n.val≤6*q+9 → 16*p≤n.val*(4*p-h) →
      ExteriorPairBound q p n.val → LowerRow q p := by decide +kernel

theorem remaining_small_rows {q p s : Nat} (F : Family p s q) (hp : 0<p) (even : q%2=0)
    (nontrivial : 6≤q) : LowerRow q p := by
  have hi : q≤16 := by
    apply Classical.byContradiction
    intro h
    have h18 : 18≤q := by omega
    by_cases big : 256≤q
    · exact tight_equitable_host_excluded F hp even big
    · exact finite_host_excluded F hp even h18 (by omega)
  have small : 4*p-(q*q+q+1)≤q+4 := by
    apply Nat.le_of_not_gt
    intro gap
    exact finite_connected_host_excluded F even nontrivial (by omega) gap
  have hpos := principal_positive F hp
  have top : 4*p-(q*q+q+1)≠q+3 := fun eq => small_principal_top_excluded F hp even nontrivial hi eq
  have os := exterior_size_linear F even hp
  have cq := principal_mass_cauchy F hp
  have pq := graph_exterior_pair_bound F hp
  have mul := Nat.mul_le_mul hi hi
  have pbound : p<75 := by omega
  let i : Fin 6 := ⟨(q-6)/2,by omega⟩
  have eq : 6+2*i.val=q := by dsimp [i]; omega
  have row := table i ⟨p,pbound⟩
  dsimp only at row
  rw [eq] at row
  exact row hpos small top ⟨s,by omega⟩ os cq pq

#print axioms remaining_small_rows
end Erdos552.ExteriorGraph
