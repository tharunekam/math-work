import E358Collision0366
import E358A0bd.FirstMoment

/-!
# Counting separated collisions with a bounded later length

The prefix sums and blocks are the unchanged definitions from the original
w9061630 development. The parity theorem is from `E358Collision0366`, due to
session 0366. The local sliding-sum identity follows the same finite-sum
calculation used there; strict increase recovers a block from its positive
length and weight.

For each earlier block, the later length has fixed parity. Its half-length
index therefore identifies at most one later block. Combining this injection
with the first-moment estimate gives a bound uniform in the length cutoff.
This does not estimate the remaining collisions with unbounded later length.
-/

namespace Erdos358PrimeBlocks

open Finset

/-- Separated equal-weight blocks whose later block has length at most `L`. -/
noncomputable def separatedShort (x L : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((blocks x) ×ˢ (blocks x)).filter fun q =>
    q.1.2 < q.2.1 ∧
      total q.1.1 + total q.2.2 = total q.1.2 + total q.2.1 ∧
        q.2.2 - q.2.1 ≤ L

private theorem short_weight_eq_sum (a j : ℕ) :
    total (a + j) - total a =
      ∑ i ∈ range j, Nat.nth Nat.Prime (a + i + 1) := by
  simp [total, sum_range_add]

private theorem short_weight_strictMono {j : ℕ} (hj : 0 < j) :
    StrictMono (fun a => total (a + j) - total a) := by
  intro a c hac
  change total (a + j) - total a < total (c + j) - total c
  rw [short_weight_eq_sum, short_weight_eq_sum]
  apply sum_lt_sum
  · intro i _
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime
      (by omega : a + i + 1 < c + i + 1)).le
  · refine ⟨0, mem_range.mpr hj, ?_⟩
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- For each earlier block, parity leaves at most `ceil (L / 2)` later lengths. -/
theorem short_separated_card_le (x L : ℕ) :
    (separatedShort x L).card ≤ ((L + 1) / 2) * (blocks x).card := by
  classical
  let key (q : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × ℕ :=
    (q.1, (q.2.2 - q.2.1 - 1) / 2)
  calc
    (separatedShort x L).card ≤
        ((blocks x) ×ˢ range ((L + 1) / 2)).card := by
      apply card_le_card_of_injOn key
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
        obtain ⟨hp, _, _, hbound⟩ := mem_filter.mp h
        have hcd : c < d := (mem_filter.mp (mem_product.mp hp).2).2.1
        change d - c ≤ L at hbound
        change ((a, b), (d - c - 1) / 2) ∈
          (blocks x) ×ˢ range ((L + 1) / 2)
        refine mem_product.mpr ⟨(mem_product.mp hp).1, mem_range.mpr ?_⟩
        omega
      · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h₁ ⟨⟨a', b'⟩, ⟨e, f⟩⟩ h₂ hkey
        have ha : a = a' :=
          congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) hkey
        have hb : b = b' :=
          congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.2) hkey
        subst a'
        subst b'
        have hindex : (d - c - 1) / 2 = (f - e - 1) / 2 :=
          congrArg Prod.snd hkey
        obtain ⟨hp₁, _, heq₁, _⟩ := mem_filter.mp h₁
        obtain ⟨hp₂, _, heq₂, _⟩ := mem_filter.mp h₂
        have hcd : c < d := (mem_filter.mp (mem_product.mp hp₁).2).2.1
        have hef : e < f := (mem_filter.mp (mem_product.mp hp₂).2).2.1
        change total a + total d = total b + total c at heq₁
        change total a + total f = total b + total e at heq₂
        have hweight : total d - total c = total f - total e := by omega
        have hparity₁ := block_weight_mod_two c d hcd.le
        have hparity₂ := block_weight_mod_two e f hef.le
        have hlength : d - c = f - e := by omega
        have hd : c + (d - c) = d := Nat.add_sub_of_le hcd.le
        have hf : e + (d - c) = f := by omega
        have hslide : total (c + (d - c)) - total c =
            total (e + (d - c)) - total e := by
          rw [hd, hf]
          exact hweight
        have hstart : c = e :=
          (short_weight_strictMono (by omega : 0 < d - c)).injective hslide
        have hend : d = f := by omega
        exact Prod.ext rfl (Prod.ext hstart hend)
    _ = ((L + 1) / 2) * (blocks x).card := by simp [Nat.mul_comm]

/-- The linear bound holds eventually with one threshold for every cutoff. -/
theorem short_separated_eventually_linear :
    ∀ᶠ x : ℕ in Filter.atTop, ∀ L : ℕ,
      (separatedShort x L).card ≤ (8 * ((L + 1) / 2)) * x := by
  filter_upwards [blocks_eventually_le_eight_mul] with x hx
  intro L
  calc
    (separatedShort x L).card ≤ ((L + 1) / 2) * (blocks x).card :=
      short_separated_card_le x L
    _ ≤ ((L + 1) / 2) * (8 * x) := Nat.mul_le_mul_left _ hx
    _ = (8 * ((L + 1) / 2)) * x := by ring

end Erdos358PrimeBlocks
