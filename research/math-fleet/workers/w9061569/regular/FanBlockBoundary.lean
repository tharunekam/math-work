import Mathlib

namespace Erdos552

/-- One eligible neighbor per target block, with distinct endpoints by codegree uniqueness. -/
theorem fan_block_covered_card {V : Type*} [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (hs : Symmetric A)
    (hc4 : ∀ {x y a b : V}, x ≠ y → A x a → A y a → A x b → A y b → a = b)
    (u : V) (X T U : Finset V) (huT : u ∉ T)
    (hX : ∀ x ∈ X, A u x)
    (hOne : ∀ x ∈ X, (T.filter (A x)).card = 1)
    (hU : ∀ y, y ∈ U ↔ y ∈ T ∧ ∃ x ∈ X, A x y) :
    U.card = X.card := by
  have hd : (↑X : Set V).PairwiseDisjoint (fun x => T.filter (A x)) := by
    intro x hx y hy hxy
    change Disjoint (T.filter (A x)) (T.filter (A y))
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have he : u = z := hc4 hxy
      (hs (hX x (by simpa using hx))) (hs (hX y (by simpa using hy)))
      (Finset.mem_filter.mp hzx).2 (Finset.mem_filter.mp hzy).2
    subst z
    exact huT (Finset.mem_filter.mp hzx).1
  have he : X.biUnion (fun x => T.filter (A x)) = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
      exact (hU y).mpr ⟨(Finset.mem_filter.mp hyx).1, x, hx,
        (Finset.mem_filter.mp hyx).2⟩
    · intro hy
      obtain ⟨hyT, x, hx, hxy⟩ := (hU y).mp hy
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hyT, hxy⟩⟩
  rw [← he, Finset.card_biUnion hd]
  calc
    ∑ x ∈ X, (T.filter (A x)).card = ∑ _x ∈ X, (1 : ℕ) :=
      Finset.sum_congr rfl hOne
    _ = X.card := by simp

/-- The cross-block leave demand is exactly the block size minus eligible degree. -/
theorem fan_block_leave_demand (B d covered missing : ℕ)
    (hcover : covered + 1 = d) (hpart : covered + missing = B) :
    missing + d = B + 1 := by omega

/-- Two endpoints that cannot share a fan block must use exceptional neighbors. -/
theorem fan_block_exceptional_degree (q m dx dy jx jy ex ey K : ℤ)
    (hdx : q-K ≤ dx) (hdy : q-K ≤ dy) (hm : m ≤ q+1)
    (hj : jx+jy ≤ m) (hx : dx=jx+ex) (hy : dy=jy+ey) :
    q-2*K-1 ≤ ex+ey := by omega

/-- Exact leading coefficient of the boundary cross-class reciprocity equation. -/
theorem fan_boundary_cross_coefficient (r t b : ℤ)
    (ht : t=r*r) (hb : b=t-r) :
    (b+2-2*r)*b-b*(2*t-b)+4*r*(t-2)=2*b+4*(t-2*r) := by
  subst b
  subst t
  ring

/-- The leading discrepancy is strictly positive for each square shift r ≥ 4. -/
theorem fan_boundary_positive_gap (r t : ℤ)
    (hr : 4 ≤ r) (ht : t=r*r) : 0 < t-2*r := by
  have h := mul_nonneg (show 0 ≤ r from by omega) (show 0 ≤ r-4 from by omega)
  nlinarith only [ht, hr, h]

end Erdos552

#print axioms Erdos552.fan_block_covered_card
#print axioms Erdos552.fan_block_leave_demand
#print axioms Erdos552.fan_block_exceptional_degree
#print axioms Erdos552.fan_boundary_cross_coefficient
#print axioms Erdos552.fan_boundary_positive_gap
