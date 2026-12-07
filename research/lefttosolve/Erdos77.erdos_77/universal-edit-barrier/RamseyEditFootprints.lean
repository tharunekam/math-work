import RamseyEditBudget
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped symmDiff

namespace RamseyEditBarrier

variable {α : Type*} [DecidableEq α]

/-- All edit masks supported on the indicated coordinates up to radius h. -/
def editMasks (coords : Finset α) (h : ℕ) : Finset (Finset α) :=
  (Finset.range (h+1)).biUnion (fun j => coords.powersetCard j)

theorem card_editMasks (coords : Finset α) (h : ℕ) :
    (editMasks coords h).card = ball coords.card h := by
  unfold editMasks ball
  rw [Finset.card_biUnion (coords.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp only [Finset.card_powersetCard]

/-- Projected graph words obtained by flipping a bounded set of coordinates. -/
def coveredWords (coords : Finset α) (centres : Finset (Finset α)) (h : ℕ) :
    Finset (Finset α) :=
  centres.biUnion (fun c => (editMasks coords h).image (fun a => c ∆ a))

theorem mem_coveredWords {coords : Finset α} {centres : Finset (Finset α)}
    {c w : Finset α} {h : ℕ} (hc : c ∈ centres) (hsub : w ∆ c ⊆ coords)
    (hdist : (w ∆ c).card ≤ h) : w ∈ coveredWords coords centres h := by
  apply Finset.mem_biUnion.mpr
  refine ⟨c, hc, Finset.mem_image.mpr ⟨w ∆ c, ?_, ?_⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨(w ∆ c).card,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hdist),
      Finset.mem_powersetCard.mpr ⟨hsub, rfl⟩⟩
  · ext x
    by_cases hx : x ∈ w <;> by_cases hc' : x ∈ c <;> simp [Finset.mem_symmDiff, hx, hc']

theorem card_coveredWords_le (coords : Finset α) (centres : Finset (Finset α)) (h : ℕ) :
    (coveredWords coords centres h).card ≤ centres.card * ball coords.card h := by
  calc
    _ ≤ ∑ c ∈ centres, ((editMasks coords h).image (fun a => c ∆ a)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ centres, (editMasks coords h).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = _ := by simp [card_editMasks, nsmul_eq_mul]

/-- Exact integer cost for choosing vertices in the hereditary union bound. -/
theorem choice_exponent (n d s t : ℕ) (hn : n ≤ 2^d) (ht : 128*(d+1) ≤ t) :
    (2*n)^(128*s) ≤ 2^(s*t) := by
  have hbase : 2*n ≤ 2^(d+1) := by
    calc
      2*n = n*2 := Nat.mul_comm _ _
      _ ≤ 2^d*2 := Nat.mul_le_mul_right 2 hn
      _ = 2^(d+1) := (pow_succ _ _).symm
  calc
    _ ≤ (2^(d+1))^(128*s) := Nat.pow_le_pow_left hbase _
    _ = 2^(s*(128*(d+1))) := by rw [← pow_mul]; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left s ht)

end RamseyEditBarrier

#print axioms RamseyEditBarrier.card_editMasks
#print axioms RamseyEditBarrier.mem_coveredWords
#print axioms RamseyEditBarrier.card_coveredWords_le
#print axioms RamseyEditBarrier.choice_exponent
