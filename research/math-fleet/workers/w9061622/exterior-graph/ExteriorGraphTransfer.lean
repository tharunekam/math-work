module

public import ExteriorFiniteSum
public import HostCubicBase

@[expose] public section

namespace Erdos552.ExteriorGraph

/-- The two parts are the union of p leave squares and its s exterior vertices. -/
abbrev Vertex (p s : Nat) := Sum (Fin (4*p)) (Fin s)

/-- The graph input consists of ordinary simple adjacency, whole leave cycles,
and host degree q+3 with two exterior neighbors for each marked vertex. -/
structure Family (p s q : Nat) where
  adjacent : Vertex p s → Vertex p s → Bool
  symmetric : ∀ u v, adjacent u v = adjacent v u
  loopless : ∀ u, adjacent u u = false
  squareFree : HostCubic.SquareFree (fun u v => adjacent u v = true)
  label : Fin p → Fin 4 → Fin (4*p)
  cover : ∀ u, ∃ i j, label i j = u
  injective : ∀ i, HostCubic.Injective (label i)
  leave : ∀ i, HostCubic.wholeLeave (fun u v => adjacent u v = true) (fun j => Sum.inl (label i j))
  exteriorDegree : ∀ u, finiteSum (fun w : Fin s => (adjacent (.inl u) (.inr w)).toNat) = 2
  degree : ∀ u, finiteSum (fun v : Fin (4*p) => (adjacent (.inl u) (.inl v)).toNat) +
    finiteSum (fun w : Fin s => (adjacent (.inl u) (.inr w)).toNat) = q+3

variable {p s q : Nat}

def coreAdj (F : Family p s q) (u v : Fin (4*p)) := (F.adjacent (.inl u) (.inl v)).toNat
def crossAdj (F : Family p s q) (u : Fin (4*p)) (w : Fin s) := (F.adjacent (.inl u) (.inr w)).toNat
def exteriorAdj (F : Family p s q) (v w : Fin s) := (F.adjacent (.inr v) (.inr w)).toNat

def coreNeighbors (F : Family p s q) (w : Fin s) := finiteSum (fun u => crossAdj F u w)

def exteriorApply (F : Family p s q) (x : Fin s → Nat) (w : Fin s) :=
  finiteSum (fun v => exteriorAdj F w v * x v)

private theorem through_unique {A : Type} [DecidableEq A] (g : A → A → Bool) (symm : ∀ a b, g a b = g b a)
    (square : HostCubic.SquareFree (fun a b => g a b = true)) {u w z : A} (diff : u ≠ w)
    (uz : g u z = true) (wz : g w z = true) (v : A) :
    (g u v).toNat * (g v w).toNat = if v=z then 1 else 0 := by
  by_cases eq : v=z
  · subst v
    simp [uz, symm z w, wz]
  · by_cases h : g u v = true
    · have second : g v w = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        have ew : g w v = true := (symm w v).trans e
        exact eq (square u w v z diff h ew uz wz)
      simp [eq,second]
    · simp [eq,Bool.eq_false_iff.mpr h]

/-- The number of length-two walks between two vertices of the host. -/
def walks (F : Family p s q) (a b : Vertex p s) : Nat :=
  finiteSum (fun v => (F.adjacent a (.inl v)).toNat*(F.adjacent (.inl v) b).toNat) +
  finiteSum (fun v => (F.adjacent a (.inr v)).toNat*(F.adjacent (.inr v) b).toNat)

theorem unique_walk_count (F : Family p s q) {a b : Vertex p s} (diff : a ≠ b)
    (common : ∃ z, F.adjacent a z = true ∧ F.adjacent b z = true) : walks F a b = 1 := by
  obtain ⟨z,az,bz⟩ := common
  have counts := through_unique F.adjacent F.symmetric F.squareFree diff az bz
  have first := sum_congr (fun v : Fin (4*p) => counts (Sum.inl v))
  have second := sum_congr (fun v : Fin s => counts (Sum.inr v))
  unfold walks
  rw [first,second]
  cases z with
  | inl k => simp [sum_delta,sum_const]
  | inr k => simp [sum_delta,sum_const]

/-- Entrywise form of CB+BE=J. The unique common neighbor is derived from
C4-freeness and the original whole-leave-component hypothesis. -/
theorem cross_block_identity (F : Family p s q) (u : Fin (4*p)) (w : Fin s) :
    finiteSum (fun v => coreAdj F u v * crossAdj F v w) +
    finiteSum (fun v => crossAdj F u v * exteriorAdj F v w) = 1 := by
  classical
  obtain ⟨i,j,rfl⟩ := F.cover u
  let a : Vertex p s := .inl (F.label i j)
  let b : Vertex p s := .inr w
  have diff : a ≠ b := by intro h; dsimp [a,b] at h; cases h
  apply unique_walk_count F diff
  apply Classical.byContradiction
  intro no
  obtain ⟨k,e,_⟩ := (F.leave i j b diff).mp no
  dsimp [b] at e
  cases e

theorem core_degree (F : Family p s q) (u : Fin (4*p)) : finiteSum (coreAdj F u) = q+1 := by
  have total := F.degree u
  rw [F.exteriorDegree u] at total
  change finiteSum (coreAdj F u) + 2 = q+3 at total
  omega

/-- Column form Ek+(q+1)k=4p·1. Here k(w) counts the host neighbors of
exterior vertex w lying in the selected union of squares. -/
theorem exterior_neighbor_equation (F : Family p s q) (w : Fin s) :
    (q+1)*coreNeighbors F w + exteriorApply F (coreNeighbors F) w = 4*p := by
  have summed := sum_congr (fun u : Fin (4*p) => cross_block_identity F u w)
  rw [sum_add,sum_const,Nat.mul_one] at summed
  have first : finiteSum (fun u => finiteSum (fun v => coreAdj F u v * crossAdj F v w)) =
        (q+1)*coreNeighbors F w := by
    rw [sum_swap]
    calc _ = finiteSum (fun v => (q+1)*crossAdj F v w) := by
           apply sum_congr
           intro v
           calc _ = finiteSum (fun u => crossAdj F v w * coreAdj F v u) := by
                  apply sum_congr
                  intro u
                  have eq : coreAdj F u v = coreAdj F v u := congrArg Bool.toNat (F.symmetric (.inl u) (.inl v))
                  rw [eq,Nat.mul_comm]
                _ = (q+1)*crossAdj F v w := by rw [sum_scale,core_degree,Nat.mul_comm]
         _ = _ := sum_scale (q+1) _
  have second : finiteSum (fun u => finiteSum (fun v => crossAdj F u v * exteriorAdj F v w)) =
        exteriorApply F (coreNeighbors F) w := by
    rw [sum_swap]
    apply sum_congr
    intro v
    calc _ = finiteSum (fun u => exteriorAdj F w v * crossAdj F u v) := by
           apply sum_congr
           intro u
           have eq : exteriorAdj F v w = exteriorAdj F w v := congrArg Bool.toNat (F.symmetric (.inr v) (.inr w))
           rw [eq,Nat.mul_comm]
         _ = _ := sum_scale _ _
  rwa [first,second] at summed

/-- The bound on each exterior core degree is an ordinary integer quotient. -/
theorem exterior_degree_cap (F : Family p s q) (w : Fin s) : coreNeighbors F w ≤ (4*p)/(q+1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.mul_comm]
  have h := exterior_neighbor_equation F w
  omega

/-- Double-counting the two external edges at every selected vertex. -/
theorem total_core_neighbors (F : Family p s q) : finiteSum (coreNeighbors F) = 8*p := by
  change finiteSum (fun w => finiteSum (fun u => crossAdj F u w)) = 8*p
  rw [sum_swap]
  have eq := sum_congr (fun u : Fin (4*p) => F.exteriorDegree u)
  change finiteSum (fun u => finiteSum (crossAdj F u)) = finiteSum (fun _ : Fin (4*p) => 2) at eq
  rw [eq,sum_const]
  omega

/-- Double-counted quadratic exterior energy, without any spectral hypothesis. -/
theorem neighbor_energy (F : Family p s q) :
    finiteSum (fun w => coreNeighbors F w * exteriorApply F (coreNeighbors F) w) +
      (q+1)*finiteSum (fun w => (coreNeighbors F w)^2) = 32*p^2 := by
  have entry (w : Fin s) : coreNeighbors F w * exteriorApply F (coreNeighbors F) w +
      (q+1)*(coreNeighbors F w)^2 = (4*p)*coreNeighbors F w := by
    have eq := exterior_neighbor_equation F w
    have scale := congrArg (fun x => x*coreNeighbors F w) eq
    grind only
  have total := sum_congr entry
  rw [sum_add,sum_scale,sum_scale,total_core_neighbors] at total
  have right : (4*p)*(8*p) = 32*p^2 := by grind only
  rwa [right] at total

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.cross_block_identity
#print axioms Erdos552.ExteriorGraph.exterior_neighbor_equation
#print axioms Erdos552.ExteriorGraph.exterior_degree_cap
#print axioms Erdos552.ExteriorGraph.total_core_neighbors
#print axioms Erdos552.ExteriorGraph.neighbor_energy
