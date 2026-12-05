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

/-- One vertex below the equality order, each true diagonal avoider has
the two consecutive degree possibilities. -/
theorem near_saturated_degree {n k : ℕ} (hk : 1≤k)
    (near : n+2=2*SimpleGraph.classicalRamsey (k-1) k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (i : Fin n) :
    G.degree i=SimpleGraph.classicalRamsey (k-1) k-2 ∨
    G.degree i=SimpleGraph.classicalRamsey (k-1) k-1 := by
  classical
  have r:=asymmetric_degree_cap G hk red blue i
  have b:=asymmetric_degree_cap Gᶜ hk blue (by simpa using red) i
  rw [SimpleGraph.degree_compl,Fintype.card_fin] at b
  have low:=G.degree_lt_card_verts i
  rw [Fintype.card_fin] at low
  omega

/-- At order 2 R(k−1,k)−2, any two diagonal Ramsey avoiders related by a
Seidel switch either agree in degree everywhere or interchange the two
admissible labeled degrees at every vertex. -/
theorem near_saturated_ramsey_orbit {n k : ℕ} (hk : 1≤k)
    (near : n+2=2*SimpleGraph.classicalRamsey (k-1) k)
    (G H : SimpleGraph (Fin n)) (s : Fin n → Bool) (switch : Switches G H s)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k) :
    (∀i, G.degree i=H.degree i) ∨
    (∀i, G.degree i+H.degree i+3=2*SimpleGraph.classicalRamsey (k-1) k) := by
  classical
  by_cases empty : n=0
  · left
    intro i
    have hi:=i.isLt
    omega
  let z : Fin n:=⟨0,by omega⟩
  have gz:=near_saturated_degree hk near G gr gb z
  have hz:=near_saturated_degree hk near H hr hb z
  have even : n%2=0 := by omega
  by_cases eq : G.degree z=H.degree z
  · left
    intro i
    have gi:=near_saturated_degree hk near G gr gb i
    have hi:=near_saturated_degree hk near H hr hb i
    have p:=(switch_degree_parity G H s switch i z).mpr (.inl even)
    omega
  · right
    intro i
    have gi:=near_saturated_degree hk near G gr gb i
    have hi:=near_saturated_degree hk near H hr hb i
    have p:=(switch_degree_parity G H s switch i z).mpr (.inl even)
    omega

end Erdos77NativeSwitch

#print axioms Erdos77NativeSwitch.saturated_degree
#print axioms Erdos77NativeSwitch.saturated_ramsey_orbit_unique

#print axioms Erdos77NativeSwitch.near_saturated_degree
#print axioms Erdos77NativeSwitch.near_saturated_ramsey_orbit
