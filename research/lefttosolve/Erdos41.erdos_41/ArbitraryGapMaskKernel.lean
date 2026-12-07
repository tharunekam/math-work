module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.ArbitraryGapMaskKernel

/-- A proper difference of labels of disjoint native edges is never native. -/
theorem matching_label {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {x y u v p q : Nat} (hx : P x) (hy : P y) (hu : P u) (hv : P v) (hp : P p) (hq : P q)
    (xy : x<y) (uv : u<v) (yv : y≠v) (ux : u≠x) (pq : p≠q) :
    (y-x)+q ≠ (v-u)+p := by
  intro h
  have perm := hP [y,u,q] [x,v,p]
    (by intro z h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> assumption)
    (by intro z h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> assumption)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hy' := perm.mem_iff.mp (show y∈[y,u,q] from .head _)
  have hu' := perm.mem_iff.mp (show u∈[y,u,q] from .tail _ (.head _))
  have hx' := perm.mem_iff.mpr (show x∈[x,v,p] from .head _)
  have hv' := perm.mem_iff.mpr (show v∈[x,v,p] from .tail _ (.head _))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy' hu' hx' hv'
  omega

/-- The squared leaf count pays for the maximum possible number of deleted edges. -/
theorem star_charge {k b : Nat} (hk : 1≤k) (hb : b≤2*k) :
    (k+1)*b ≤ 4*(k*k) := by
  have h1 := Nat.mul_le_mul_left (k+1) hb
  have h2 := Nat.mul_le_mul_right (2*k) (show k+1≤2*k by omega)
  have eq : (2*k)*(2*k)=4*(k*k) := by
    rw [show 4=2*2 by decide]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  omega

/-- Repeated disjoint-star choices retain enough square mass. -/
inductive Packing : Nat → Nat → Nat → Prop where
  | nil : Packing 0 0 0
  | single {edges p S lost : Nat} : lost≤4 → Packing edges p S →
      Packing (edges+lost) (p+1) S
  | many {edges p S lost k : Nat} : 2≤k → lost≤4*(k*k) → Packing edges p S →
      Packing (edges+lost) p (S+k*(k-1))

theorem packing_budget {m p S : Nat} (pack : Packing m p S) : m ≤ 4*p+8*S := by
  induction pack with
  | nil => decide
  | single h _ ih => omega
  | @many edges p S lost k hk h _ ih =>
      have twice := Nat.mul_le_mul_left k (show k≤2*(k-1) by omega)
      have comm : k*(2*(k-1))=2*(k*(k-1)) := Nat.mul_left_comm _ _ _
      have bound := Nat.mul_le_mul_left 4 twice
      rw [comm] at bound
      omega

theorem matching_or_leaf_mass {m p S : Nat} (pack : Packing m p S) :
    m≤8*p ∨ m≤16*S := by
  have h := packing_budget pack
  omega

end Erdos41.ArbitraryGapMaskKernel
