import FiniteCodec
import Finite113

/-!
The two-block argument follows the proof of the canonical
`OMA.R_Erdos39_erdos_39_R2.two_block_core`, credited there to @sanchan.
Here it is restricted to the finite family and the decoder's bounded domain.
-/

namespace Erdos39.CodedFinite113

open FiniteCodec

def codedBlock (j : ℕ) : Finset ℕ :=
  (Finite113.points j).image (encode 113)

def witness : Finset ℕ := (Finset.range 114).biUnion codedBlock

private theorem inBand_of_mem {j x : ℕ} (hj : j ≤ 113) (hx : x ∈ Finite113.points j) :
    InBand j x := Finset.mem_Ico.mp ((Finite113.scale_spec hj).1 hx)

private theorem log_le {j x : ℕ} (hj : j ≤ 113) (hx : x ∈ Finite113.points j) :
    Nat.log 2 x ≤ 113 := by
  have h := inBand_of_mem hj hx
  rw [Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2]
  exact hj

private theorem cross_ne {i j a b u v : ℕ} (hi : i ≤ 113) (hj : j ≤ 113) (hne : i ≠ j)
    (ha : a ∈ Finite113.points i) (hb : b ∈ Finite113.points i)
    (hu : u ∈ Finite113.points j) (hv : v ∈ Finite113.points j)
    (hab : b < a) (huv : v < u) : a - b ≠ u - v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Finite113.different_scales hlt hj ha hb hu hv hab huv
  · exact (Finite113.different_scales hgt hi hu hv ha hb huv hab).symm

private theorem match_blocks {i j a b u v : ℕ} (hi : i ≤ 113) (hj : j ≤ 113)
    (ha : a ∈ Finite113.points i) (hb : b ∈ Finite113.points j)
    (hu : u ∈ Finite113.points i) (hv : v ∈ Finite113.points j) (hs : a + b = u + v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  by_cases he : i = j
  · subst j
    exact (Finite113.scale_spec hi).2.1 a ha u hu b hb v hv hs
  · rcases lt_trichotomy a u with h | h | h
    · exact False.elim (cross_ne hi hj he hu ha hb hv h (by omega) (by omega))
    · exact Or.inl ⟨h, by omega⟩
    · exact False.elim (cross_ne hi hj he ha hu hv hb h (by omega) (by omega))

private theorem origin {z : ℕ} (hz : z ∈ witness) :
    ∃ j ≤ 113, ∃ x ∈ Finite113.points j, encode 113 x = z := by
  obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
  exact ⟨j, by have := Finset.mem_range.mp hj; omega, x, hx, he⟩

/-- The coded union of all 114 blocks is a single finite Sidon witness. -/
theorem witness_isSidon : IsSidon (witness : Set ℕ) := by
  intro x hx y hy z hz w hw he
  obtain ⟨i, hi, a, ha, rfl⟩ := origin hx
  obtain ⟨k, hk, u, hu, rfl⟩ := origin hy
  obtain ⟨j, hj, b, hb, rfl⟩ := origin hz
  obtain ⟨l, hl, v, hv, rfl⟩ := origin hw
  obtain ⟨hs, hlabels⟩ := decode (by decide : 0 < 113) hi hj hk hl
    (inBand_of_mem hi ha) (inBand_of_mem hj hb) (inBand_of_mem hk hu) (inBand_of_mem hl hv) he
  rcases hlabels with ⟨hik, hjl⟩ | ⟨hil, hjk⟩
  · subst k
    subst l
    rcases match_blocks hi hj ha hb hu hv hs with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
    · exact Or.inl ⟨congrArg (encode 113) hau, congrArg (encode 113) hbv⟩
    · exact Or.inr ⟨congrArg (encode 113) hav, congrArg (encode 113) hbu⟩
  · subst l
    subst k
    rcases match_blocks hi hj ha hb hv hu (by omega) with ⟨hav, hbu⟩ | ⟨hau, hbv⟩
    · exact Or.inr ⟨congrArg (encode 113) hav, congrArg (encode 113) hbu⟩
    · exact Or.inl ⟨congrArg (encode 113) hau, congrArg (encode 113) hbv⟩

theorem codedBlock_card {j : ℕ} (hj : j ≤ 113) :
    (codedBlock j).card = (Finite113.points j).card := by
  classical
  let f : ↥(Finite113.points j) → ℕ := fun x => encode 113 x.val
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (encode_injective_on 113 (by decide) (log_le hj a.property)
      (log_le hj b.property) he)
  have heq : Finset.univ.image f = codedBlock j := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
  rw [← heq, Finset.card_image_of_injective _ hf]
  simp

theorem codedBlock_location {j : ℕ} (hj : j ≤ 113) :
    codedBlock j ⊆ Finset.Ico (451 * 2 ^ j) (451 * 2 ^ (j + 1)) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hxlo, hxhi⟩ := inBand_of_mem hj hx
  have he := encode_size (by decide : 0 < 113) (log_le hj hx)
  change 451 * x ≤ encode 113 x ∧ encode 113 x ≤ 451 * x + 225 at he
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

theorem codedBlock_subset {j : ℕ} (hj : j ≤ 113) : codedBlock j ⊆ witness := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hx⟩

/-- Each scaled half-open interval captures at least the prescribed count inside
the same finite Sidon set. -/
theorem witness_scale_count {j : ℕ} (hj : j ≤ 113) :
    2 ^ j ≤ (witness ∩ Finset.Ico (451 * 2 ^ j) (451 * 2 ^ (j + 1))).card ^ 2 * (j + 2) ^ 4 := by
  have sub : codedBlock j ⊆ witness ∩ Finset.Ico (451 * 2 ^ j) (451 * 2 ^ (j + 1)) := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨codedBlock_subset hj hx, codedBlock_location hj hx⟩
  have hcard := Finset.card_le_card sub
  rw [codedBlock_card hj] at hcard
  exact (Finite113.scale_spec hj).2.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 2))

end Erdos39.CodedFinite113
