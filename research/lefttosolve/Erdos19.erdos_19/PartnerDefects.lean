import Mathlib

namespace Erdos19Packing

open Finset

/-- At a fixed point, at most one color fails to exchange it with a distinct
point. The remaining colors have to supply all the other possible partners. -/
theorem unique_defective_partner {n : ℕ} (mate : Fin n → Fin n → Fin n)
    (pairing : ∀ u v : Fin n, u ≠ v → ∃ k : Fin n, mate k u = v ∧ mate k v = u)
    (x k l : Fin n)
    (hk : mate k x = x ∨ mate k (mate k x) ≠ x)
    (hl : mate l x = x ∨ mate l (mate l x) ≠ x) : k = l := by
  classical
  by_contra hkl
  have covers : univ.erase x ⊆ ((univ.erase k).erase l).image (fun j => mate j x) := by
    intro y hy
    have hxy : x ≠ y := (mem_erase.mp hy).1.symm
    obtain ⟨j, hto, hback⟩ := pairing x y hxy
    have avoids (q : Fin n) (bad : mate q x = x ∨ mate q (mate q x) ≠ x) : j ≠ q := by
      rintro rfl
      rcases bad with fixed | broken
      · exact hxy (fixed.symm.trans hto)
      · exact broken (by rw [hto]; exact hback)
    exact mem_image.mpr ⟨j, mem_erase.mpr ⟨avoids l hl,
      mem_erase.mpr ⟨avoids k hk, mem_univ j⟩⟩, hto⟩
  have bound : (univ.erase x).card ≤ ((univ.erase k).erase l).card :=
    (card_le_card covers).trans card_image_le
  have same : (univ.erase x).card = (univ.erase k).card := by
    rw [card_erase_of_mem (mem_univ x), card_erase_of_mem (mem_univ k)]
  rw [same] at bound
  exact (not_lt_of_ge bound) (card_erase_lt_of_mem (mem_erase.mpr ⟨Ne.symm hkl, mem_univ l⟩))

/-- Two colors with a failed round trip at the same point must coincide. -/
theorem unique_broken_partner {n : ℕ} (mate : Fin n → Fin n → Fin n)
    (pairing : ∀ u v : Fin n, u ≠ v → ∃ k : Fin n, mate k u = v ∧ mate k v = u)
    (x k l : Fin n) (hk : mate k (mate k x) ≠ x) (hl : mate l (mate l x) ≠ x) :
    k = l :=
  unique_defective_partner mate pairing x k l (Or.inr hk) (Or.inr hl)

end Erdos19Packing
