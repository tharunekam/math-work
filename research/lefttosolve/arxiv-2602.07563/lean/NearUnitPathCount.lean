import Mathlib

namespace WastlundNearUnitPath

/-- An injective integer rank confines the number of visits to the available
ranks in a rectangle. For a monotone queue path the rank is row plus deaths. -/
theorem rectangle {ι : Type*} (visits : Finset ι) (row deaths : ι → ℕ)
    {lo hi top : ℕ} (hinj : Function.Injective (fun i => row i + deaths i))
    (hrow : ∀ i ∈ visits, lo ≤ row i ∧ row i ≤ hi)
    (hdeath : ∀ i ∈ visits, deaths i ≤ top) :
    visits.card ≤ hi + top + 1 - lo := by
  classical
  let rank := fun i => row i + deaths i
  have hs : visits.image rank ⊆ Finset.Icc lo (hi+top) := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl, hu⟩ := hrow i hi'
    exact Finset.mem_Icc.mpr ⟨hl.trans (Nat.le_add_right _ _), Nat.add_le_add hu (hdeath i hi')⟩
  calc
    visits.card = (visits.image rank).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.Icc lo (hi+top)).card := Finset.card_le_card hs
    _ = _ := by simp

/-- With strictly increasing total jump count, a suffix of width A in the
row variable and height B in deaths permits at most 1+A+B selected states. -/
theorem occupancy {N k A B : ℕ} (visits : Finset (Fin N))
    (row deaths : Fin N → ℕ) (hmono : StrictMono (fun i => row i + deaths i))
    (hrow : ∀ i ∈ visits, k ≤ row i + A ∧ row i ≤ k)
    (hdeath : ∀ i ∈ visits, deaths i ≤ B) :
    visits.card ≤ 1 + A + B := by
  have hl : ∀ i ∈ visits, k - A ≤ row i ∧ row i ≤ k := by
    intro i hi
    obtain ⟨h, h'⟩ := hrow i hi
    exact ⟨by omega, h'⟩
  have h := rectangle visits row deaths hmono.injective hl hdeath
  omega

end WastlundNearUnitPath
