import Mathlib

/-! Selecting physical columns after eliminating coordinates on a set of
exceptional chambers. The four coefficient types can be the free coordinate
groups of the four actual lists of columns. -/
namespace W112.ExceptionalChambers

variable {G K P B E S : Type*}
variable [AddCommGroup G] [AddCommGroup K] [AddCommGroup P]
variable [AddCommGroup B] [AddCommGroup E]

/-- Suppose the basis selected on G already gives independent integral
coordinates on its image. The discarded P-coordinates can be prescribed
by genuine relations, and a relation zero on P vanishes on the other
exceptional coordinates K. The selected G-basis and the unchanged K
columns then give unique integral coordinates on the entire image. -/
theorem select (u : G →+ E) (v : K →+ E) (w : P →+ E) (i : B →+ G)
    (dG : S → G) (dK : S → K) (dP : S → P)
    (relations : ∀ g k p, u g + v k + w p = 0 ↔
      ∃ z, dG z = g ∧ dK z = k ∧ dP z = p)
    (basisSpans : ∀ g, ∃ b, u g = u (i b))
    (basisIndependent : Function.Injective (u.comp i))
    (prescribe : Function.Surjective dP)
    (detect : ∀ z, dP z = 0 → dK z = 0)
    (g : G) (k : K) (p : P) :
    ∃! bk : B × K, u (i bk.1) + v bk.2 = u g + v k + w p := by
  obtain ⟨z, hz⟩ := prescribe p
  have killed := (relations (dG z) (dK z) p).mpr ⟨z, rfl, rfl, hz⟩
  have negate : u (dG z) + v (dK z) = -w p := eq_neg_of_add_eq_zero_left killed
  obtain ⟨b, hb⟩ := basisSpans (g - dG z)
  have rep : u (i b) + v (k - dK z) = u g + v k + w p := by
    calc
      _ = u g + v k - (u (dG z) + v (dK z)) := by
        rw [← hb, map_sub, map_sub]
        abel
      _ = _ := by rw [negate, sub_neg_eq_add]
  refine ⟨(b, k - dK z), rep, ?_⟩
  rintro ⟨b', k'⟩ heq
  change u (i b') + v k' = u g + v k + w p at heq
  have same := heq.trans rep.symm
  have diff : u (i b' - i b) + v (k' - (k - dK z)) + w 0 = 0 := by
    rw [map_sub, map_sub, map_zero, add_zero]
    calc
      _ = (u (i b') + v k') - (u (i b) + v (k - dK z)) := by abel
      _ = 0 := sub_eq_zero.mpr same
  obtain ⟨t, _, ht, hp⟩ := (relations _ _ _).mp diff
  have hk : k' = k - dK z := sub_eq_zero.mp (ht.symm.trans (detect t hp))
  rw [hk] at same
  have hbb : b' = b := basisIndependent (add_right_cancel same)
  exact Prod.ext hbb hk

/-- A right inverse on the actual discarded coordinates and integral or
rational detection of zero on them give the two elimination conditions. -/
theorem elimination_data (dP : S → P) (dK : S → K) (sectionP : P → S)
    (rightInverse : ∀ p, dP (sectionP p) = p)
    (reconstruct : ∀ z, dK z = dK (sectionP (dP z)))
    (zeroAtOrigin : dK (sectionP 0) = 0) :
    Function.Surjective dP ∧ ∀ z, dP z = 0 → dK z = 0 := by
  refine ⟨fun p => ⟨sectionP p, rightInverse p⟩, ?_⟩
  intro z hz
  rw [reconstruct z, hz, zeroAtOrigin]

end W112.ExceptionalChambers
