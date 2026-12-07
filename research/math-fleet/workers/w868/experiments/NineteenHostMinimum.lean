import W868Draft.NineteenCover
import W868Draft.NineteenFaceWitness
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option warningAsError true

namespace W868.NineteenCover

open W868.SmallestNonfold.Data (face)

def hostBadSizes : Set ℕ := {k | ∃ F : Finset (Fin 22), F.card = k ∧
    ¬∃ f : Fin 29 → Fin 3, ∀ i ∈ F, Rainbow f i}

theorem all_eighteen_fold (F : Finset (Fin 22)) (few : F.card ≤ 18) :
    ∃ f : Fin 29 → Fin 3, ∀ i ∈ F, Rainbow f i := by
  let left := Finset.univ \ F
  have lim : 4 ≤ left.card := by
    change 4 ≤ (Finset.univ \ F).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B,sub,sz⟩ := Finset.exists_subset_card_eq lim
  let e : Fin 4 ≃o ↥B := B.orderIsoOfFin sz
  let v (k : Fin 4) : Fin 22 := (e k).val
  have mono : StrictMono v := fun _ _ h => e.strictMono h
  obtain ⟨f,good⟩ := four_deletions_fold (v 0) (v 1) (v 2) (v 3)
    (mono (by decide)) (mono (by decide)) (mono (by decide))
  refine ⟨f,?_⟩
  intro i hi
  have ne (k : Fin 4) : i ≠ v k := by
    intro h
    have missing : v k ∉ F := (Finset.mem_sdiff.mp (sub (e k).property)).2
    exact missing (h ▸ hi)
  exact good i (ne 0) (ne 1) (ne 2) (ne 3)

/-- Minimum over ALL subfamilies of the 22 listed triangles of this host,
not just subfamilies contained in the previously saved nineteen. -/
theorem least_host_faces : IsLeast hostBadSizes 19 := by
  constructor
  · let F := Finset.univ.image W868.SmallestNonfold.Nineteen.chosen
    refine ⟨F, ?_, ?_⟩
    · change (Finset.univ.image W868.SmallestNonfold.Nineteen.chosen).card = 19
      decide
    · rintro ⟨f,good⟩
      apply W868.SmallestNonfold.Nineteen.noThreeColoring
      refine ⟨f,?_⟩
      rintro a b c ⟨k,hk⟩
      have h := good (W868.SmallestNonfold.Nineteen.chosen k)
        (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
      unfold Rainbow at h
      rw [hk] at h
      exact h
  · rintro k ⟨F,card,bad⟩
    by_contra h
    exact bad (all_eighteen_fold F (by omega))

end W868.NineteenCover

#print axioms W868.NineteenCover.all_eighteen_fold
#print axioms W868.NineteenCover.least_host_faces
