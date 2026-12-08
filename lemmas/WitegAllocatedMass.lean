import WitegLeastDonor
import WitegRefinedTagMass

/-! Apply the six-slab prices to the allocation reconstructed from the
residual ordinary-prime product. The only endpoint charges belong to
donors whose stripped successor is one. -/

namespace WitegAllocatedMass

open WitegRefinedPrices WitegTagCancellation WitegSixSlabFloor

/-- The residual abundance bound with no allocation or edge-price hypotheses.
Its endpoint factors are stated directly in terms of the stripped cost. -/
theorem residual_abundance (stripped : Nat → Nat) {tags pending : List Nat} {L Z w z : Nat}
    {permit : Nat → Bool} (hL : 2 ≤ L) (evenL : L % 2 = 0) (hw : 2 ≤ w)
    (poolDistinct : (tags ++ pending).Nodup)
    (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map stripped).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧
      ∃ k i j : Nat, 0 < k ∧ (w^i * (z^j * stripped p)) % 2 = 1 ∧
        p+1 = 2^k * (w^i * (z^j * stripped p)) ∧ (0 < j → min L Z ≤ z)) :
    product (fun p => ratio (max 2 p)) pending ≤
      product (cost tags fun q => max (max L (2*q-1)) (tagFloor L Z w tags permit q)) tags *
      product (fun p => if stripped p = 1 then cap (max 2 p) else 1) pending := by
  have positive (p : Nat) (hp : p ∈ pending) : 0 < stripped p := by
    obtain ⟨_,_,k,i,j,_,_,form,_⟩ := ground p hp
    by_cases zero : stripped p = 0
    · simp [zero] at form
    · omega
  obtain ⟨assign,unused,allocated,ends,edge⟩ := WitegLeastDonor.capacity_allocation stripped
    hL evenL hw poolDistinct positive sizes prime ledger ground
  have disjoint (p : Nat) (hp : p ∈ pending) (ht : p ∈ tags) : False :=
    (List.nodup_append.mp poolDistinct).2.2 p ht p hp rfl
  have estimate := donor_floor_bound pending tags unused assign
    (fun q => max (max L (2*q-1)) (tagFloor L Z w tags permit q)) disjoint
    (fun p hp => sizes p (List.mem_append_right _ hp)) allocated edge
  have prices (p : Nat) (hp : p ∈ pending) :
      endpointPrice assign p = if stripped p = 1 then cap (max 2 p) else 1 := by
    cases h : assign p with
    | none => simp only [endpointPrice, h, if_pos ((ends p hp).mp h)]
    | some q =>
      have ne : stripped p ≠ 1 := by
        intro one
        have absent := (ends p hp).mpr one
        rw [h] at absent
        contradiction
      simp only [endpointPrice,h,if_neg ne]
  have congr (ps : List Nat) (sub : ∀ p ∈ ps, p ∈ pending) :
      product (endpointPrice assign) ps =
      product (fun p => if stripped p = 1 then cap (max 2 p) else 1) ps := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [product, prices p (sub p (by simp)), ih (fun q hq => sub q (List.mem_cons_of_mem _ hq))]
  rw [congr pending (fun _ h => h)] at estimate
  exact estimate

end WitegAllocatedMass
