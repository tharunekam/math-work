module
public import LowQuotientGraph
public import LowFamilyOrder
import all LowExteriorHosts
import all ExteriorGraphTransfer
import all ExteriorWeightProfile
@[expose] public section
namespace Erdos552.ExteriorGraph

abbrev active {p s q : Nat} (F : Family p s q) (w : Fin s) := 0<coreNeighbors F w

def internalAdj {p s q : Nat} (F : Family p s q) (w v : Fin s) :=
  if active F w ∧ active F v then F.adjacent (.inr w) (.inr v) else false

private theorem internal_sym {p s q : Nat} (F : Family p s q) (w v : Fin s) :
    internalAdj F w v=internalAdj F v w := by
  by_cases h : active F w ∧ active F v
  · simp only [internalAdj,if_pos h,if_pos (And.intro h.2 h.1)]
    exact F.symmetric _ _
  · have rev : ¬ (active F v ∧ active F w) := fun z => h ⟨z.2,z.1⟩
    simp only [internalAdj,if_neg h,if_neg rev]

private theorem internal_true {p s q : Nat} (F : Family p s q) {w v : Fin s}
    (h : internalAdj F w v=true) : active F w ∧ active F v ∧ F.adjacent (.inr w) (.inr v)=true := by
  unfold internalAdj at h
  split at h <;> simp_all

/-- The active exterior subgraph has at least 1+d(D−1) vertices if a vertex
has d active neighbors, each of which has at least D active neighbors. -/
theorem active_two_walk_bound {p s q : Nat} (F : Family p s q) (D : Nat) (w : Fin s)
    (hw : 0<coreNeighbors F w)
    (mindeg : ∀ v, 0<coreNeighbors F v → D≤finiteSum (fun u => (internalAdj F v u).toNat)) :
    let d := finiteSum (fun u => (internalAdj F w u).toNat)
    D*d+1 ≤ finiteSum (fun v => if 0<coreNeighbors F v then 1 else 0) + d := by
  let g := internalAdj F
  let d := finiteSum (fun u => (g w u).toNat)
  let walk (a b : Fin s) := finiteSum (fun z => (g a z).toNat*(g z b).toNat)
  have sym (a b : Fin s) : g a b = g b a := internal_sym F a b
  have sf : HostCubic.SquareFree (fun a b => g a b=true) := by
    intro a b x y ne ax bx ay by'
    have h := F.squareFree (.inr a) (.inr b) (.inr x) (.inr y) (by simpa using ne)
      (internal_true F ax).2.2 (internal_true F bx).2.2 (internal_true F ay).2.2 (internal_true F by').2.2
    exact Sum.inr.inj h
  have point (v : Fin s) : walk w v+(if v=w then 1 else 0) ≤
      (if 0<coreNeighbors F v then 1 else 0)+d*(if v=w then 1 else 0) := by
    by_cases h : v=w
    · subst v
      have e (z : Fin s) : (g w z).toNat*(g z w).toNat=(g w z).toNat := by
        rw [sym z w]; cases g w z <;> decide
      have hd : walk w w=d := sum_congr e
      simp [hd,hw,Nat.add_comm]
    · by_cases hc : ∃ z, g w z=true ∧ g v z=true
      · obtain ⟨z,az,bz⟩ := hc
        have eq := sum_congr (through_unique g sym sf (Ne.symm h) az bz)
        have id : walk w v=1 := eq.trans (sum_delta z)
        have hv : 0<coreNeighbors F v := (internal_true F bz).1
        simp [id,h,hv]
      · have e (z : Fin s) : (g w z).toNat*(g z v).toNat = 0 := by
          rw [sym z v]
          by_cases hz : g w z=true
          · have hv : g v z=false := Bool.eq_false_iff.mpr (fun f => hc ⟨z,hz,f⟩)
            simp [hv]
          · simp [Bool.eq_false_iff.mpr hz]
        have id : walk w v=0 := by change finiteSum _=0; rw [sum_congr e,sum_const,Nat.mul_zero]
        simp [id,h]
  have upper := sum_mono point
  rw [sum_add,sum_add,sum_scale,sum_delta,Nat.mul_one] at upper
  have lower : D*d≤finiteSum (walk w) := by
    change _≤finiteSum (fun v => finiteSum (fun u => (g w u).toNat*(g u v).toNat))
    rw [sum_swap]
    have row (z : Fin s) : D*(g w z).toNat ≤ finiteSum (fun v => (g w z).toNat*(g z v).toNat) := by
      rw [sum_scale]
      by_cases e : g w z=true
      · have hz : 0<coreNeighbors F z := (internal_true F e).2.1
        simpa [e] using mindeg z hz
      · simp [Bool.eq_false_iff.mpr e]
    have le := sum_mono row
    rw [sum_scale] at le
    exact le
  change D*d+1 ≤ _+d
  omega

/-- The graph with six marked squares and quotient degree four cannot be
four-cycle-free, whatever its number of exterior vertices. -/
theorem six_squares_four_impossible {s : Nat} (F : Family 6 s 4) : False := by
  have cap (v : Fin s) : coreNeighbors F v≤2 := by
    by_cases h : coreNeighbors F v≤2
    · exact h
    · have bad := class_inactive F (coreNeighbors F v) (by omega) (Or.inr (by change 3≤coreNeighbors F v; omega))
      have absent := unoccupied F _ bad v
      exact False.elim (absent rfl)
  have simple (v : Fin s) : coreNeighbors F v=0 ∨ coreNeighbors F v=1 ∨ coreNeighbors F v=2 := by
    have := cap v; omega
  have row (v : Fin s) : weightGroup F 1 v+2*weightGroup F 2 v=coreNeighbors F v := by
    rcases simple v with h|h|h <;> simp [weightGroup,h]
  have mass := sum_congr row
  rw [sum_add,sum_scale,total_core_neighbors] at mass
  have pair := class_paired F 1 (by decide) (by decide)
  change 1*weightCount F 1=2*weightCount F 2 at pair
  change weightCount F 1+2*weightCount F 2=48 at mass
  have cnt (v : Fin s) : (if 0<coreNeighbors F v then 1 else 0)=weightGroup F 1 v+weightGroup F 2 v := by
    rcases simple v with h|h|h <;> simp [weightGroup,h]
  have nodes := sum_congr cnt
  rw [sum_add] at nodes
  change finiteSum (fun v => if 0<coreNeighbors F v then 1 else 0)=weightCount F 1+weightCount F 2 at nodes
  have reg (v : Fin s) (hv : 0<coreNeighbors F v) : 7≤finiteSum (fun z => (internalAdj F v z).toNat) := by
    have bound (u : Fin s) : exteriorAdj F v u * coreNeighbors F u ≤ 2*(internalAdj F v u).toNat := by
      by_cases hu : 0<coreNeighbors F u
      · simp only [internalAdj,if_pos (And.intro hv hu),exteriorAdj]
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ (cap u)
      · have hz : coreNeighbors F u=0 := by omega
        simp [hz]
    have size := sum_mono bound
    rw [sum_scale] at size
    change exteriorApply F (coreNeighbors F) v ≤ 2*finiteSum (fun u => (internalAdj F v u).toNat) at size
    have eq := exterior_neighbor_equation F v
    change 5*coreNeighbors F v + exteriorApply F (coreNeighbors F) v=24 at eq
    have := cap v
    omega
  have pos : 0<weightCount F 1 := by omega
  obtain ⟨w,hw⟩ := class_nonempty F 1 pos
  have activeW : 0<coreNeighbors F w := by omega
  have high := reg w activeW
  have low := active_two_walk_bound F 7 w activeW reg
  dsimp only at low
  omega

end Erdos552.ExteriorGraph
#print axioms Erdos552.ExteriorGraph.active_two_walk_bound
#print axioms Erdos552.ExteriorGraph.six_squares_four_impossible
