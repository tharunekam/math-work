module
prelude
public import Init.Data.Nat.Dvd
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Range
public import Init.Data.List.Pairwise
import Init.Data.List.Lemmas
import Init.Data.Nat.Gcd
import Init.Data.Nat.Lemmas
import Init.Data.Array.Lemmas
import Init.Data.List.Impl
import Init.Data.List.Nat.Range
import Init.Data.AC
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.Classical

public section

namespace Force8191Wheel

@[expose] def anchorProduct (j : Nat) : Nat :=
  #[1, 1303, 3301, 3361, 4301203, 4379383, 11094661, 14456343283][j]?.getD 0

@[expose] def base (j b c : Nat) : Nat := 2 ^ b * 41 ^ c * anchorProduct j - 1

@[expose] def coeff (p : Nat) : Nat := if p = 41983 ∨ p = 131071 ∨ p = 166783 then 4 else 6
@[expose] def scale : Nat := 1000000000000
@[expose] def price (p : Nat) : Nat := scale * coeff p / (3 * (p - 1)) + 1

private def gridValue (i : Nat) : Nat := base (i/125) (i/5%25 + 1) (i%5)

/-- First test divisibility by three and then take a single gcd with the product of
the other sixteen trial divisors. Each rejection still checks proper divisibility. -/
private def divisorAt (i : Nat) : Nat :=
  let p := gridValue i
  if p % 3 = 0 then 3 else Nat.gcd p 124518601954722086291392237795

private def kept (i : Nat) : Bool :=
  let p := gridValue i
  let d := divisorAt i
  decide (5641 < p ∧ p ≠ 8191 ∧ ¬(1 < d ∧ d < p ∧ p % d = 0))

private def block (r : Nat) : List Nat :=
  let ix := (List.range 25).map (fun i => 25*r+i)
  (ix.filter kept).map gridValue

def grid : List Nat := (List.range 40).flatMap block

private theorem flatten_sum (rs : List Nat) :
    ((rs.flatMap block).map price).sum = (rs.map (fun i => ((block i).map price).sum)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem block_0 : ((block 0).map price).sum = 37203751 := by decide +kernel
private theorem block_1 : ((block 1).map price).sum = 31787983 := by decide +kernel
private theorem block_2 : ((block 2).map price).sum = 3124775 := by decide +kernel
private theorem block_3 : ((block 3).map price).sum = 14173596 := by decide +kernel
private theorem block_4 : ((block 4).map price).sum = 250229 := by decide +kernel
private theorem block_5 : ((block 5).map price).sum = 0 := by decide +kernel
private theorem block_6 : ((block 6).map price).sum = 8184863 := by decide +kernel
private theorem block_7 : ((block 7).map price).sum = 11874 := by decide +kernel
private theorem block_8 : ((block 8).map price).sum = 3684 := by decide +kernel
private theorem block_9 : ((block 9).map price).sum = 195 := by decide +kernel
private theorem block_10 : ((block 10).map price).sum = 79448218 := by decide +kernel
private theorem block_11 : ((block 11).map price).sum = 15284 := by decide +kernel
private theorem block_12 : ((block 12).map price).sum = 18680 := by decide +kernel
private theorem block_13 : ((block 13).map price).sum = 4685 := by decide +kernel
private theorem block_14 : ((block 14).map price).sum = 292 := by decide +kernel
private theorem block_15 : ((block 15).map price).sum = 177110 := by decide +kernel
private theorem block_16 : ((block 16).map price).sum = 243863 := by decide +kernel
private theorem block_17 : ((block 17).map price).sum = 73702 := by decide +kernel
private theorem block_18 : ((block 18).map price).sum = 5681 := by decide +kernel
private theorem block_19 : ((block 19).map price).sum = 95 := by decide +kernel
private theorem block_20 : ((block 20).map price).sum = 60999 := by decide +kernel
private theorem block_21 : ((block 21).map price).sum = 238 := by decide +kernel
private theorem block_22 : ((block 22).map price).sum = 250 := by decide +kernel
private theorem block_23 : ((block 23).map price).sum = 6 := by decide +kernel
private theorem block_24 : ((block 24).map price).sum = 5 := by decide +kernel
private theorem block_25 : ((block 25).map price).sum = 2788 := by decide +kernel
private theorem block_26 : ((block 26).map price).sum = 236 := by decide +kernel
private theorem block_27 : ((block 27).map price).sum = 229 := by decide +kernel
private theorem block_28 : ((block 28).map price).sum = 7 := by decide +kernel
private theorem block_29 : ((block 29).map price).sum = 6 := by decide +kernel
private theorem block_30 : ((block 30).map price).sum = 29268 := by decide +kernel
private theorem block_31 : ((block 31).map price).sum = 361 := by decide +kernel
private theorem block_32 : ((block 32).map price).sum = 4 := by decide +kernel
private theorem block_33 : ((block 33).map price).sum = 3 := by decide +kernel
private theorem block_34 : ((block 34).map price).sum = 3 := by decide +kernel
private theorem block_35 : ((block 35).map price).sum = 22 := by decide +kernel
private theorem block_36 : ((block 36).map price).sum = 4 := by decide +kernel
private theorem block_37 : ((block 37).map price).sum = 5 := by decide +kernel
private theorem block_38 : ((block 38).map price).sum = 3 := by decide +kernel
private theorem block_39 : ((block 39).map price).sum = 5 := by decide +kernel

theorem grid_total : (grid.map price).sum = 174823002 := by
  rw [grid, flatten_sum]
  change ([((block 0).map price).sum, ((block 1).map price).sum, ((block 2).map price).sum, ((block 3).map price).sum, ((block 4).map price).sum, ((block 5).map price).sum, ((block 6).map price).sum, ((block 7).map price).sum, ((block 8).map price).sum, ((block 9).map price).sum, ((block 10).map price).sum, ((block 11).map price).sum, ((block 12).map price).sum, ((block 13).map price).sum, ((block 14).map price).sum, ((block 15).map price).sum, ((block 16).map price).sum, ((block 17).map price).sum, ((block 18).map price).sum, ((block 19).map price).sum, ((block 20).map price).sum, ((block 21).map price).sum, ((block 22).map price).sum, ((block 23).map price).sum, ((block 24).map price).sum, ((block 25).map price).sum, ((block 26).map price).sum, ((block 27).map price).sum, ((block 28).map price).sum, ((block 29).map price).sum, ((block 30).map price).sum, ((block 31).map price).sum, ((block 32).map price).sum, ((block 33).map price).sum, ((block 34).map price).sum, ((block 35).map price).sum, ((block 36).map price).sum, ((block 37).map price).sum, ((block 38).map price).sum, ((block 39).map price).sum] : List Nat).sum = _
  rw [block_0, block_1, block_2, block_3, block_4, block_5, block_6, block_7, block_8, block_9, block_10, block_11, block_12, block_13, block_14, block_15, block_16, block_17, block_18, block_19, block_20, block_21, block_22, block_23, block_24, block_25, block_26, block_27, block_28, block_29, block_30, block_31, block_32, block_33, block_34, block_35, block_36, block_37, block_38, block_39]
  decide

theorem base_mem_grid {j b c p : Nat} (hj : j < 8) (hb : 1 ≤ b) (hb' : b ≤ 25)
    (hc : c < 5) (hp : p = base j b c) (hsize : 5641 < p) (hne : p ≠ 8191)
    (hprime : ∀ d, 1 < d → d < p → p % d ≠ 0) : p ∈ grid := by
  let i := 125*j + 5*(b-1) + c
  have hi : i < 1000 := by dsimp [i]; omega
  have hi0 : i / 125 = j := by dsimp [i]; omega
  have hi1 : i / 5 % 25 + 1 = b := by dsimp [i]; omega
  have hi2 : i % 5 = c := by dsimp [i]; omega
  have hv : gridValue i = p := by simpa only [gridValue, hi0, hi1, hi2] using hp.symm
  unfold grid
  apply List.mem_flatMap.mpr
  refine ⟨i/25, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨?_, ?_⟩, hv⟩⟩
  · apply List.mem_map.mpr
    exact ⟨i%25, List.mem_range.mpr (by omega), by omega⟩
  · unfold kept
    simp only [hv, decide_eq_true_eq]
    refine ⟨hsize, hne, ?_⟩
    rintro ⟨h1, h2, h3⟩
    exact hprime _ h1 h2 h3

theorem single_budget (p L : Nat) (hp : 1 < p) :
    scale * (coeff p * (L / (p-1))) ≤ (3 * price p) * L := by
  have hp0 : 0 < 3 * (p-1) := by omega
  have round := Nat.le_of_lt (Nat.lt_mul_div_succ (scale * coeff p) hp0)
  change scale * coeff p ≤ 3 * (p-1) * price p at round
  calc
    scale * (coeff p * (L / (p-1))) = (scale * coeff p) * (L / (p-1)) := by ac_rfl
    _ ≤ (3 * (p-1) * price p) * (L / (p-1)) := Nat.mul_le_mul_right _ round
    _ = (3 * price p) * ((p-1) * (L / (p-1))) := by ac_rfl
    _ ≤ (3 * price p) * L := Nat.mul_le_mul_left _ (Nat.mul_div_le L (p-1))

theorem scaled_sum (ps : List Nat) (L : Nat) (hpos : ∀ p ∈ ps, 1 < p) :
    scale * (ps.map (fun p => coeff p * (L/(p-1)))).sum ≤ (3 * (ps.map price).sum) * L := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hs := single_budget p L (hpos p (List.mem_cons_self ..))
    have ht := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] using Nat.add_le_add hs ht

theorem subset_sum (xs ys : List Nat) (f : Nat → Nat) (nd : xs.Nodup)
    (mem : ∀ p ∈ xs, p ∈ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨np, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp (mem p (List.mem_cons_self ..))
    have ht : ∀ q ∈ xs, q ∈ before ++ after := by
      intro q hq
      have h := mem q (List.mem_cons_of_mem _ hq)
      simp only [List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact Or.inl h
      · exact False.elim (np (h ▸ hq))
      · exact Or.inr h
    have hs := ih (before ++ after) nd' ht
    simp only [List.map_cons, List.map_append, List.sum_append, List.sum_cons] at hs ⊢
    omega

/-- Applies the finite rectangle to any list of distinct admissible base primes. -/
theorem finite_budget (ps : List Nat) (L : Nat) (nd : ps.Nodup)
    (rep : ∀ p ∈ ps, ∃ j b c, j < 8 ∧ 1 ≤ b ∧ b ≤ 25 ∧ c < 5 ∧ p = base j b c)
    (size : ∀ p ∈ ps, 5641 < p) (absent : 8191 ∉ ps)
    (prime : ∀ p ∈ ps, ∀ d, 1 < d → d < p → p % d ≠ 0) :
    scale * (ps.map (fun p => coeff p * (L/(p-1)))).sum ≤ (3 * 174823002) * L := by
  have mem : ∀ p ∈ ps, p ∈ grid := by
    intro p hp
    obtain ⟨j,b,c,hj,hb,hb',hc,he⟩ := rep p hp
    exact base_mem_grid hj hb hb' hc he (size p hp) (fun h => absent (h ▸ hp)) (prime p hp)
  have sum := subset_sum ps grid price nd mem
  rw [grid_total] at sum
  exact Nat.le_trans (scaled_sum ps L (fun p hp => Nat.lt_trans (by decide) (size p hp)))
    (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 sum))

/-- Combine the verified finite grid with the upper bound for the two infinite tails. -/
theorem room_for_tail : 174823002 + 160000 < 175000000 := by decide

end Force8191Wheel

