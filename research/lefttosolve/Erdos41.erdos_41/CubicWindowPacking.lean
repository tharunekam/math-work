module
prelude
public import ListTripleBridge
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Data.List.Pairwise
public import Init.Data.Int.Order
public import Init.Omega

@[expose] public section
namespace Erdos41.CubicWindowPacking

structure Row where
  x : Nat
  y : Nat
  z : Nat

def Row.valid (r : Row) (P : Nat → Prop) : Prop :=
  P r.x ∧ P r.y ∧ P r.z ∧ r.x < r.y ∧ r.y < r.z

def Row.signedValue (r : Row) : Int := (r.x : Int)+r.y-r.z

private theorem support (P : Nat → Prop) {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) :
    ∀ v, v ∈ [a,b,c] → P v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

theorem signed_injective (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (r s : Row) (hr : r.valid P) (hs : s.valid P)
    (same : r.signedValue = s.signedValue) : r = s := by
  obtain ⟨x,y,z⟩ := r
  obtain ⟨u,v,w⟩ := s
  rcases hr with ⟨hx,hy,hz,hxy,hyz⟩
  rcases hs with ⟨hu,hv,hw,huv,hvw⟩
  change x < y at hxy
  change y < z at hyz
  change u < v at huv
  change v < w at hvw
  change (x : Int)+y-z = (u : Int)+v-w at same
  have perm : [x,y,w].Perm [u,v,z] :=
    uniq _ _ (support _ hx hy hw) (support _ hu hv hz) rfl rfl
      (by simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
  have hz' := perm.mem_iff.mpr (show z ∈ [u,v,z] by simp)
  have hx' := perm.mem_iff.mp (show x ∈ [x,y,w] by simp)
  have hu' := perm.mem_iff.mpr (show u ∈ [u,v,z] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz' hx' hu'
  have hwz : w=z := by omega
  have hxu : x=u := by omega
  have hyv : y=v := by omega
  cases hwz; cases hxu; cases hyv; rfl

/-- All windows and all surviving ranks may use a common signed integer budget.
A list of distinct valid records can use at most the size of that interval. -/
theorem shared_capacity (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List Row) (H : Nat) (distinct : rows.Nodup)
    (valid : ∀ r ∈ rows, r.valid P)
    (bound : ∀ r ∈ rows, -(H : Int) ≤ r.signedValue ∧ r.signedValue ≤ (H : Int)) :
    rows.length ≤ 2*H+1 := by
  let code (r : Row) := (r.signedValue+(H : Int)).toNat
  have codes : (rows.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro r s hr hs hne he
    have br := bound r hr
    have bs := bound s hs
    apply hne
    apply signed_injective P uniq r s (valid r hr) (valid s hs)
    change (r.signedValue+(H : Int)).toNat = (s.signedValue+(H : Int)).toNat at he
    omega
  have covered : (rows.map code) ⊆ List.range (2*H+1) := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    have br := bound r hr
    apply List.mem_range.mpr
    dsimp only [code]
    omega
  simpa only [List.length_map, List.length_range] using codes.length_le_of_subset covered

end Erdos41.CubicWindowPacking
#print axioms Erdos41.CubicWindowPacking.signed_injective
#print axioms Erdos41.CubicWindowPacking.shared_capacity
