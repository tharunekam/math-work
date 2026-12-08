prelude
import WitegAllocatedMass

namespace WitegRecordedMass
open WitegRefinedPrices WitegTagCancellation WitegSixSlabFloor

/-- Product of the ceiling prices in the row block's recorded tag order. -/
def floorProduct (floors : List (Nat × Nat)) : Rat := product cap (floors.map Prod.snd)

theorem cap_nonneg {p : Nat} (hp : 2 ≤ p) : 0 ≤ cap p := by
  have pos : (0 : Rat) < ((p-1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right (c := ((p-1 : Nat) : Rat)) _ pos
  rw [Rat.zero_mul,cap,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact Rat.natCast_nonneg

private theorem endpoint_nonneg (stripped : Nat → Nat) (ps : List Nat) :
    0 ≤ product (fun p => if stripped p = 1 then cap (max 2 p) else 1) ps := by
  induction ps with
  | nil => exact (by decide : (0 : Rat) ≤ 1)
  | cons p ps ih =>
    apply Rat.mul_nonneg _ ih
    change (0 : Rat) ≤ (if stripped p = 1 then cap (max 2 p) else 1)
    by_cases h : stripped p = 1
    · rw [if_pos h]; exact cap_nonneg (Nat.le_max_left _ _)
    · rw [if_neg h]; decide

/-- Per-tag recorded floors can be used in any order as long as they
correspond to the original tag list, with the same tag-to-floor pairing. -/
theorem recorded_prices (tags : List Nat) (height : Nat → Nat) (floors : List (Nat × Nat))
    (members : ∀ q ∈ floors.map Prod.fst, q ∈ tags)
    (dominates : ∀ q f, (q,f) ∈ floors → 2 ≤ f ∧ f ≤ height q) :
    0 ≤ product (WitegRefinedPrices.cost tags height) (floors.map Prod.fst) ∧
    product (WitegRefinedPrices.cost tags height) (floors.map Prod.fst) ≤ floorProduct floors := by
  induction floors with
  | nil => exact ⟨(by decide : (0 : Rat) ≤ 1), Rat.le_refl⟩
  | cons pair rest ih =>
    obtain ⟨q,f⟩ := pair
    obtain ⟨floorPos,order⟩ := dominates q f (by simp)
    obtain ⟨tailPos,tailBound⟩ := ih
      (fun p hp => members p (List.mem_cons_of_mem _ hp))
      (fun p g h => dominates p g (List.mem_cons_of_mem _ h))
    have tag := members q (by simp)
    have below : cap (max 2 (height q)) ≤ cap f :=
      cap_antitone floorPos (Nat.le_trans order (Nat.le_max_right _ _))
    simp only [List.map_cons,product,floorProduct,WitegRefinedPrices.cost,tag,if_true]
      at tailPos tailBound ⊢
    exact ⟨Rat.mul_nonneg (cap_nonneg (Nat.le_max_left _ _)) tailPos,
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right below tailPos)
        (Rat.mul_le_mul_of_nonneg_left tailBound (cap_nonneg floorPos))⟩

/-- Replace genuine-donor six-slab floors by the certificate's single block
of recorded floors. The donor assignment and its uniqueness follow from
the actual stripped-cost product, including endpoint charges exactly once. -/
theorem pending_bound (stripped : Nat → Nat) {tags pending : List Nat} {L Z w z : Nat}
    {permit : Nat → Bool} {floors : List (Nat × Nat)}
    (hL : 2 ≤ L) (evenL : L%2=0) (hw : 2 ≤ w)
    (pool : (tags ++ pending).Nodup) (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d=1 ∨ d=q)
    (ledger : (pending.map stripped).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ permit p = true ∧ ∃ k i j : Nat, 0 < k ∧
      (w^i*(z^j*stripped p))%2=1 ∧ p+1 = 2^k*(w^i*(z^j*stripped p)) ∧ (0<j → min L Z≤z))
    (keys : floors.map Prod.fst = tags)
    (dom : ∀ q f, (q,f) ∈ floors → 2 ≤ f ∧
      f ≤ max (max L (2*q-1)) (tagFloor L Z w tags permit q)) :
    product (fun p => ratio (max 2 p)) pending ≤ floorProduct floors *
      product (fun p => if stripped p=1 then cap (max 2 p) else 1) pending := by
  have actual := WitegAllocatedMass.residual_abundance stripped hL evenL hw pool sizes prime ledger ground
  have tagBound := (recorded_prices tags _ floors (fun q h => keys ▸ h) dom).2
  rw [keys] at tagBound
  exact Rat.le_trans actual (Rat.mul_le_mul_of_nonneg_right tagBound (endpoint_nonneg stripped pending))

#print axioms recorded_prices
#print axioms pending_bound
end WitegRecordedMass
