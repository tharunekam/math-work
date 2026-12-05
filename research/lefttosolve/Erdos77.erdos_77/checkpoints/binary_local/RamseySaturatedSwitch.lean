import RamseyNativeSwitch
import RamseyDegreeWindow

namespace Erdos77NativeSwitch

open Erdos77DegreeWindow (asymmetric_degree_cap)

/-- At equality in the classical first-neighbor Ramsey bound, every genuine
diagonal avoider is regular of the forced degree. -/
theorem saturated_degree {n k : ℕ} (hk : 1≤k)
    (sat : n+1=2*SimpleGraph.classicalRamsey (k-1) k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (i : Fin n) :
    G.degree i=SimpleGraph.classicalRamsey (k-1) k-1 := by
  classical
  have r:=asymmetric_degree_cap G hk red blue i
  have b:=asymmetric_degree_cap Gᶜ hk blue (by simpa using red) i
  rw [SimpleGraph.degree_compl,Fintype.card_fin] at b
  have low:=G.degree_lt_card_verts i
  rw [Fintype.card_fin] at low
  omega

/-- If two graphs in one Seidel switching orbit are both actual diagonal
Ramsey avoiders on 2 R(k−1,k)−1 vertices, then they are the same labeled graph. -/
theorem saturated_ramsey_orbit_unique {n k : ℕ} (hk : 1≤k) (sat : n+1=2*SimpleGraph.classicalRamsey (k-1) k)
    (G H : SimpleGraph (Fin n)) (s : Fin n → Bool) (switch : Switches G H s)
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k) : H=G := by
  classical
  apply odd_equal_graphs (by omega) G H s switch
  intro i
  exact (saturated_degree hk sat G gr gb i).trans (saturated_degree hk sat H hr hb i).symm

end Erdos77NativeSwitch

#print axioms Erdos77NativeSwitch.saturated_degree
#print axioms Erdos77NativeSwitch.saturated_ramsey_orbit_unique
