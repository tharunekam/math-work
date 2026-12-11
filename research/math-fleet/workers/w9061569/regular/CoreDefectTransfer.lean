import Mathlib

namespace Erdos552

/-- Occupied private cells and forbidden high-degree cells overlap in
at most the hole budget. The cardinal bound retains that intersection. -/
theorem core_collision_cell_card {ι : Type*} [DecidableEq ι]
    (T F I : Finset ι) (h : ℕ)
    (hF : F ⊆ T) (hI : I ⊆ T) (hinter : (F ∩ I).card ≤ h) :
    F.card + I.card ≤ T.card + h := by
  have hUnion : (F ∪ I).card ≤ T.card :=
    Finset.card_le_card (Finset.union_subset hF hI)
  have hEq := Finset.card_union_add_card_inter F I
  omega

/-- A multi row has nearly one neighbor in every private cell.
Combining its minimum private degree with the collision bound
controls the number of core degrees above its complementary budget. -/
theorem core_collision_transfer (t k u a h r p f : ℤ)
    (hu : t + 1 - k = u)
    (hp : k - a - h - r + 1 ≤ p)
    (hf : f + p ≤ t + h) :
    f ≤ u + a + 2*h + r - 2 := by omega

/-- Aggregate the high-degree bound, with the remaining core rows
using at most b=u+1-A internal slots. -/
theorem core_defect_bound (t u A h r f D E : ℤ)
    (hA : 1 ≤ A)
    (hf : f ≤ u + A + 2*h + r - 2)
    (hD : D ≤ (u+1-A)*t + (A-1)*f)
    (hE : E ≤ D + (A-1)*r) :
    E ≤ (u+1-A)*t + (A-1)*(u+A+2*h+2*r-2) := by
  have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ A-1 by omega)
  nlinarith only [hD, hE, hm]

/-- At the first excess-core-size boundary, one ordinary multi row
forces an order window of constant width (no assumption of zero holes). -/
theorem core_one_multi_order (t g h r D E N : ℤ)
    (hD : D ≤ 1+2*h+r) (hnonneg : 0 ≤ D)
    (hE : E = D+r)
    (hN : N = t*(g+1)+h-E) :
    t*(g+1)-1-h-2*r ≤ N ∧ N ≤ t*(g+1)+h-r := by
  constructor <;> linarith

/-- A saturated private cell without special ordinary neighbors has
an internal perfect matching, hence its size is even. This scalar
ledger distinguishes pole and no-pole cells. -/
theorem core_one_matching_parity (g b m n e : ℤ)
    (hsize : n = g-1-b-m) (hmatch : n = 2*e) :
    g % 2 = (1+b+m) % 2 := by omega

/-- A full-cover, no-pole profile at u=1 is composite except for
degenerate orders: even core degree forces D=0, odd core degree
forces even order. State the exact divisibility alternative. -/
theorem core_one_full_cover_divisibility (t g D N : ℤ)
    (heven : D % 2 = 0)
    (hregular : g % 2 = 0 → D = 0)
    (hN : N = t*(g+1)-D) :
    N = t*(g+1) ∨ 2 ∣ N := by
  by_cases hg : g % 2 = 0
  · left
    rw [hregular hg] at hN
    linarith
  · right
    have hg' : g+1 = 2*((g+1)/2) := by omega
    have hd' : D = 2*(D/2) := by omega
    refine ⟨t*((g+1)/2)-D/2, ?_⟩
    calc
      N = t*(g+1)-D := hN
      _ = t*(2*((g+1)/2))-2*(D/2) := congrArg₂ (· - ·) (congrArg (fun x : ℤ => t*x) hg') hd'
      _ = 2*(t*((g+1)/2)-D/2) := by ring

/-- A near-full pole forces a matching on its neighbors. The entire
core-degree sum is bounded by the matching plus the missed set. -/
theorem core_pole_degree_budget (t p q u W X U D : ℤ)
    (ht : p+q=t) (hW : W ≤ p) (hX : X ≤ q)
    (hU : U+X ≤ u*q) (hD : D=W+2*X+U) :
    D ≤ t+u*q := by linarith

end Erdos552

#print axioms Erdos552.core_collision_cell_card
#print axioms Erdos552.core_collision_transfer
#print axioms Erdos552.core_defect_bound
#print axioms Erdos552.core_one_multi_order
#print axioms Erdos552.core_one_matching_parity
#print axioms Erdos552.core_one_full_cover_divisibility
#print axioms Erdos552.core_pole_degree_budget
