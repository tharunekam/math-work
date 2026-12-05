/- SPDX-License-Identifier: Apache-2.0 -/
import W19AdaptiveCubic
import W19CubicRankOrientation
import Mathlib.Order.OrderIsoNat

namespace W97AdaptiveOrientation
open Ordinal Set W97CubicForwardProfiles W97AdaptiveCuts
noncomputable section

/-- In the original indexing, a set of source centers of rank at least κ^i
has individual neighbor sections in the destination of rank at least κ^j. -/
def ManyCenters (G : SimpleGraph Host) (A : ℕ → Set Host) (i j : ℕ) : Prop :=
  typeLT (Row i) ≤ typeLT (highCenters G A id i j)

/-- Every infinite prescribed subfamily of large independent pieces in a
triangle-free counterexample has a subsequence uniformly oriented by the
rank of its sets of centers. Thresholds use the original physical-row
family indices throughout all successive Ramsey restrictions. -/
theorem homogeneous_on_infinite (G : SimpleGraph Host) (free : G.CliqueFree 3)
    (noFull : ¬ ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target)
    (A : ℕ → Set Host) (room : ∀ j, typeLT (Row (j+j)) ≤ typeLT (A j))
    (within : ∀ j, G.IsIndepSet (A j)) (J : Set ℕ) (hJ : J.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ range f ⊆ J ∧
      ((∀ i j, i < j → ManyCenters G A (f i) (f j)) ∨
       (∀ i j, i < j → ManyCenters G A (f j) (f i))) := by
  let enum : ℕ ≃o J := @Nat.Subtype.orderIsoOfNat J hJ.to_subtype
  let L (n : ℕ) := (enum n).val
  have hL : StrictMono L := fun _ _ h => enum.strictMono h
  have sub (s : ℕ → ℕ) : range (fun i => L (s i)) ⊆ J := by
    rintro _ ⟨n,rfl⟩
    exact (enum (s n)).property
  obtain ⟨g,inc,forward | noForward⟩ := W97PairRamsey.homogeneous_pairs
    (fun i j => ManyCenters G A (L i) (L j))
  · exact ⟨fun i => L (g i), fun _ _ h => hL (inc _ _ h), sub g, Or.inl forward⟩
  · obtain ⟨r,hr,backward | noBackward⟩ := W97PairRamsey.homogeneous_pairs
      (fun i j => ManyCenters G A (L (g j)) (L (g i)))
    · exact ⟨fun i => L (g (r i)), fun _ _ h => hL (inc _ _ (hr _ _ h)),
        sub (fun i => g (r i)), Or.inr backward⟩
    · let f (i : ℕ) := L (g (r i))
      have hf : StrictMono f := fun _ _ h => hL (inc _ _ (hr _ _ h))
      have quiet (i j : ℕ) (hij : i ≠ j) : ¬ ManyCenters G A (f i) (f j) := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact noForward _ _ (hr _ _ h)
        · exact noBackward j i h
      have cofinal (p q l : ℕ) : ∃ j, l < j ∧ p ≤ f j ∧ q ≤ f j := by
        have hp : p ≤ p+q+l+1 := by omega
        have hq : q ≤ p+q+l+1 := by omega
        exact ⟨p+q+l+1, by omega, hp.trans (hf.id_le _), hq.trans (hf.id_le _)⟩
      exact (noFull (W97AdaptiveCubic.triangle_free_independent_of_small_high_centers G free
        (fun i => A (f i)) f f cofinal (fun i => room (f i)) (fun i => within (f i))
        (fun i j hij => lt_of_not_ge (quiet i j hij)))).elim

/-- One choice of independent pieces inside the physical length-4j blocks
supports the many-center conclusion for every infinite set of row indices. -/
theorem physical_homogeneous_high_centers (G : SimpleGraph Host) (free : G.CliqueFree 3)
    (noFull : ¬ ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target) :
    ∃ A : ℕ → Set Host,
      (∀ j, A j ⊆ range (point ((j+j)+(j+j)))) ∧
      (∀ j, typeLT (Row (j+j)) ≤ typeLT (A j)) ∧
      (∀ j, G.IsIndepSet (A j)) ∧
      ∀ J : Set ℕ, J.Infinite → ∃ f : ℕ → ℕ, StrictMono f ∧ range f ⊆ J ∧
        ((∀ i j, i < j → ManyCenters G A (f i) (f j)) ∨
         (∀ i j, i < j → ManyCenters G A (f j) (f i))) := by
  obtain ⟨A, physical, room, within, _⟩ :=
    W97CubicRankOrientation.physical_homogeneous_heavy G free noFull
  exact ⟨A, physical, room, within, homogeneous_on_infinite G free noFull A room within⟩

end
end W97AdaptiveOrientation
