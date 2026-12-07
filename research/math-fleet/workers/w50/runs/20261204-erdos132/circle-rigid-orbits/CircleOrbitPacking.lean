import CircleOrbitPackingNat
import Mathlib

namespace Erdos132.CircleRigidTriples
open Finset
open scoped Classical

/-- Two starting ranks and four signed steps encoded in a finite interval. -/
abbrev TripleCode (W J : ℕ) := (Fin W × Fin W) × ((Fin J × Fin J) × (Fin J × Fin J))

/-- A finite, conditional transfer from the eight-quadric fibre bound and
the cyclic variation budget to the actual sixth-power numerical bound. -/
theorem finite_packing {α : Type*} (E bad : Finset α) (m W K F : ℕ) (cost : α→ℕ)
    (code : α→TripleCode W (2*(16*W/m)+1))
    (many : 24≤m) (enough : m≤2*W) (number : E.card=m*K)
    (invalid : bad.card≤6*K) (variation : (∑e∈E,cost e)≤8*W*K)
    (fibre : ∀z, (E.filter (fun e => e∉bad ∧ cost e*m≤16*W ∧ code e=z)).card≤F) :
    m^5*K≤(4*F*34^4)*W^6 := by
  classical
  let L := E.filter (fun e => 16*W<cost e*m)
  let S := E\L
  let G := S.filter (fun e => e∉bad)
  have lsub : L⊆E := filter_subset _ _
  have total : S.card+L.card=m*K := by
    change (E\L).card+L.card=m*K
    rw [card_sdiff_of_subset lsub,Nat.sub_add_cancel (card_le_card lsub),number]
  have markov : 16*W*L.card≤8*W*(m*K) := calc
    _=∑_e∈L,16*W := by simp [Nat.mul_comm]
    _≤∑e∈L,cost e*m := sum_le_sum (fun _ h => (mem_filter.mp h).2.le)
    _≤∑e∈E,cost e*m := sum_le_sum_of_subset_of_nonneg lsub (fun _ _ _ => Nat.zero_le _)
    _=(∑e∈E,cost e)*m := by rw [sum_mul]
    _≤(8*W*K)*m := Nat.mul_le_mul_right _ variation
    _=_ := by ring
  have removed : S\G ⊆ bad := by
    intro e he
    obtain ⟨hs,hg⟩ := mem_sdiff.mp he
    by_contra ne
    exact hg (mem_filter.mpr ⟨hs,ne⟩)
  have before := card_le_card removed
  have gs : G⊆S := filter_subset _ _
  rw [card_sdiff_of_subset gs] at before
  have cardGs := card_le_card gs
  have trim : S.card≤G.card+6*K := by omega
  have starts := eligible m W K S.card L.card G.card many (by omega) total markov trim
  apply orbit_power m W K G.card F enough starts
  let V := (univ : Finset (TripleCode W (2*(16*W/m)+1)))
  have subset (z : TripleCode W (2*(16*W/m)+1)) :
      G.filter (fun e => code e=z) ⊆ E.filter (fun e => e∉bad ∧ cost e*m≤16*W ∧ code e=z) := by
    intro e he
    obtain ⟨hg,eq⟩ := mem_filter.mp he
    obtain ⟨hs,valid⟩ := mem_filter.mp hg
    obtain ⟨inside,hl⟩ := mem_sdiff.mp hs
    have short : cost e*m≤16*W := le_of_not_gt
      (fun h => hl (mem_filter.mpr ⟨inside,h⟩))
    exact mem_filter.mpr ⟨inside,valid,short,eq⟩
  calc
    G.card=∑z∈V,(G.filter (fun e => code e=z)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _≤∑_z∈V,F := sum_le_sum (fun z _ => (card_le_card (subset z)).trans (fibre z))
    _=_ := by simp [V,TripleCode] <;> ring

theorem milnor_constant {α : Type*} (E bad : Finset α) (m W K : ℕ) (cost : α→ℕ)
    (code : α→TripleCode W (2*(16*W/m)+1))
    (many : 24≤m) (enough : m≤2*W) (number : E.card=m*K)
    (invalid : bad.card≤6*K) (variation : (∑e∈E,cost e)≤8*W*K)
    (fibre : ∀z, (E.filter (fun e => e∉bad ∧ cost e*m≤16*W ∧ code e=z)).card≤4374) :
    m^5*K≤23380534656*W^6 := by
  convert finite_packing E bad m W K 4374 cost code many enough number invalid variation fibre using 1 <;> norm_num

end Erdos132.CircleRigidTriples
#print axioms Erdos132.CircleRigidTriples.finite_packing
#print axioms Erdos132.CircleRigidTriples.milnor_constant
