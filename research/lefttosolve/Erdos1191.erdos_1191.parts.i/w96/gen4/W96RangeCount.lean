import W69RankConverse

/-! Counting functions of increasing sequences under a coordinatewise tail bound. -/

namespace W96RangeCount

open Set

/-- A cutoff before the mark of index `k` contains at most `k` positive marks. -/
theorem prefix_count_le_of_lt_rank {a : ℕ → ℕ} (ha : StrictMono a)
    {x k : ℕ} (hcut : x < a k) : (range a ∩ Icc 1 x).ncard ≤ k := by
  classical
  let t := (Finset.range k).image a
  have hsub : range a ∩ Icc 1 x ⊆ (t : Set ℕ) := by
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    have hnk : n < k := by
      by_contra! hle
      exact (not_lt_of_ge (ha.monotone hle)) (hn.2.trans_lt hcut)
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnk, rfl⟩
  calc
    _ ≤ (t : Set ℕ).ncard := Set.ncard_le_ncard hsub t.finite_toSet
    _ = t.card := Set.ncard_coe_finset _
    _ ≤ (Finset.range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

/-- If a monotone change of scale puts each retained old mark after its assigned
new mark, positive prefix counts can drop by at most the discarded indices plus one. -/
theorem count_transfer {a b f : ℕ → ℕ} {l q : ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (hf : Monotone f)
    (tail : ∀ n, b (l+n) ≤ f (a (q+n))) (x : ℕ) :
    (range a ∩ Icc 1 x).ncard ≤ (range b ∩ Icc 1 (f x)).ncard + (q+1) := by
  let t := (range b ∩ Icc 1 (f x)).ncard
  by_cases cut : x < a (q+(t+1))
  · have h := prefix_count_le_of_lt_rank ha cut
    change (range a ∩ Icc 1 x).ncard ≤ t + (q+1)
    omega
  · have hbcut := (tail (t+1)).trans (hf (Nat.le_of_not_gt cut))
    have h := W69RankConverse.rank_le_prefix_count b hb hbcut
    change l + (t+1) ≤ t at h
    omega

/-- Natural affine dilation, with the count interval matching the registered conjecture. -/
theorem count_transfer_affine {a b : ℕ → ℕ} {l q L C : ℕ}
    (ha : StrictMono a) (hb : StrictMono b)
    (tail : ∀ n, b (l+n) ≤ L*a (q+n)+C) (x : ℕ) :
    (range a ∩ Icc 1 x).ncard ≤ (range b ∩ Icc 1 (L*x+C)).ncard + (q+1) :=
  count_transfer (f := fun n => L*n+C) ha hb
    (fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left L h) C) tail x

end W96RangeCount
