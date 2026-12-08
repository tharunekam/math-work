import CompleteOriginalCyclicGridWithTail
import ActualWindowPhysicalLevel
import DisjointNormalizedPhysicalWords

namespace E138Regularity.Higher
open Finset E138Regularity.Straightening

/-- Positive-step coordinate of any completed slot, including its short
remainder and any unselected full slot. -/
noncomputable def completedSlotLevel {p : ℕ} [Fact p.Prime] (K : ℕ) (a q : ZMod p)
    (dr : 8*K*q.val≤p) (b : Fin (p/K+1)) : PositivePhysicalLevel :=
  originalPositivePhysicalLevel K (a+q*((b.val*K:ℕ):ZMod p)) q dr

theorem completed_slot_cyclic_value {p K : ℕ} [Fact p.Prime] (kp : 0<K) (a q : ZMod p)
    (nz : q≠0) (dr : 8*K*q.val≤p) (b : Fin (p/K+1)) (j : Fin (completeGridSlotLength p K b)) :
    (completedSlotLevel K a q dr b).cyclic (j.val:ℤ)=
      ((complete_cyclic_grid_with_tail kp a q nz ⟨b,j⟩).val:ℤ) := by
  rw [completedSlotLevel,original_level_cyclic_value]
  change ((a+q*((b.val*K:ℕ):ZMod p)+q*((j.val:ℤ):ZMod p)).val:ℤ)=
      ((a+q*((b.val*K+j.val:ℕ):ZMod p)).val:ℤ)
  apply congrArg (fun t : ZMod p => (t.val:ℤ))
  push_cast
  ring

/-- Every original host point in an outer stopped block belongs to a
unique one of at most two positive-lift intervals. This statement also
covers the short residual slot without adjoining any artificial sites. -/
theorem stopped_outer_slot_exact {p K : ℕ} [Fact p.Prime] (kp : 0<K) (a q : ZMod p)
    (nz : q≠0) (dr : 8*K*q.val≤p) (b : Fin (p/K+1)) (j : Fin (completeGridSlotLength p K b))
    (M : ℕ) :
    (∃! ns, ns∈physicalLiftCandidates 1 ∧ NormalizedPhysicalWord [completedSlotLevel K a q dr b] (j.val:ℤ) 1 (M:ℤ) ns) ↔
      1≤(complete_cyclic_grid_with_tail kp a q nz ⟨b,j⟩).val ∧
        (complete_cyclic_grid_with_tail kp a q nz ⟨b,j⟩).val≤M := by
  change (∃! ns, ns∈physicalLiftCandidates [completedSlotLevel K a q dr b].length ∧ _) ↔ _
  rw [unique_normalized_candidate_iff]
  change ((0≤(j.val:ℤ) ∧ (j.val:ℤ)<(K:ℤ)) ∧ True) ∧
      1≤(completedSlotLevel K a q dr b).cyclic (j.val:ℤ) ∧
      (completedSlotLevel K a q dr b).cyclic (j.val:ℤ)≤(M:ℤ) ↔ _
  rw [completed_slot_cyclic_value kp a q nz dr b j]
  have short := j.isLt.trans_le (complete_grid_slot_le p K kp b)
  omega

/-- In a stopped middle slot there are at most four ancestor choices.
Their disjoint fibers impose exactly the first window's zero extension
and the original coloring interval. -/
theorem stopped_middle_slot_exact {p₀ p₁ K₀ K₁ : ℕ} [Fact p₀.Prime] [Fact p₁.Prime]
    (kp : 0<K₁) (a₀ q₀ : ZMod p₀) (a₁ q₁ : ZMod p₁) (nz : q₁≠0)
    (dr₀ : 8*K₀*q₀.val≤p₀) (dr₁ : 8*K₁*q₁.val≤p₁) (b : Fin (p₁/K₁+1))
    (j : Fin (completeGridSlotLength p₁ K₁ b)) (M : ℕ) :
    let mid := completedSlotLevel K₁ a₁ q₁ dr₁ b
    let outer := originalPositivePhysicalLevel K₀ a₀ q₀ dr₀
    let y := complete_cyclic_grid_with_tail kp a₁ q₁ nz ⟨b,j⟩
    let x := a₀+q₀*(y.val:ZMod p₀)
    (∃! ns, ns∈physicalLiftCandidates 2 ∧ NormalizedPhysicalWord [mid,outer] (j.val:ℤ) 1 (M:ℤ) ns) ↔
      y.val<K₀ ∧ 1≤x.val ∧ x.val≤M := by
  intro mid outer y x
  change (∃! ns, ns∈physicalLiftCandidates [mid,outer].length ∧ _) ↔ _
  rw [unique_normalized_candidate_iff]
  have inner : mid.cyclic (j.val:ℤ)=(y.val:ℤ) := completed_slot_cyclic_value kp a₁ q₁ nz dr₁ b j
  have old : outer.cyclic (y.val:ℤ)=(x.val:ℤ) := by
    simpa only [Int.cast_natCast] using original_level_cyclic_value K₀ a₀ q₀ dr₀ (y.val:ℤ)
  change ((0≤(j.val:ℤ) ∧ (j.val:ℤ)<(K₁:ℤ)) ∧ (0≤mid.cyclic (j.val:ℤ) ∧ mid.cyclic (j.val:ℤ)<(K₀:ℤ)) ∧ True) ∧
    1≤outer.cyclic (mid.cyclic (j.val:ℤ)) ∧ outer.cyclic (mid.cyclic (j.val:ℤ))≤(M:ℤ) ↔ _
  rw [inner,old]
  have short := j.isLt.trans_le (complete_grid_slot_le p₁ K₁ kp b)
  omega

end E138Regularity.Higher
