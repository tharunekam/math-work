import RegisteredCensus

namespace MO515077.Registered

open OMA.S_mo_515077 TranslationCycles

noncomputable def upCrossings (n : ℕ) [NeZero n] (d : ℤ) : ℤ :=
  ((roster (Reached n)).map (fun x =>
    rise d (wordHeight n x : ℤ) (wordHeight n (translate n x) : ℤ))).sum

noncomputable def flatEdges (n : ℕ) [NeZero n] (d : ℤ) : ℤ :=
  ((roster (Reached n)).map (fun x =>
    flat d (wordHeight n x : ℤ) (wordHeight n (translate n x) : ℤ))).sum

/-- The signed sphere at every positive modulus counts two adjacent
translation crossings together with the horizontal edges at its own level. -/
theorem layer_crossings_flats (n : ℕ) [NeZero n] (d : ℕ) :
    (layerSize n d : ℤ) =
      upCrossings n ((d : ℤ)-1) + upCrossings n d + flatEdges n d := by
  have obs := histogram_with_flats (roster (Reached n)) (fun x => (wordHeight n x : ℤ))
    (translate n) (roster_perm _) (weak_translation_step n) (d : ℤ)
  have h := roster_count (wordHeight n) d
  rw [← layerSize_eq_card n d] at h
  rw [h] at obs
  exact obs

/-- For odd or even level the shared crossing term cancels. -/
theorem all_layer_difference (n : ℕ) [NeZero n] (d : ℕ) :
    (layerSize n (d+1) : ℤ) - (layerSize n d : ℤ) =
      upCrossings n ((d : ℤ)+1) - upCrossings n ((d : ℤ)-1) +
      flatEdges n ((d : ℤ)+1) - flatEdges n d := by
  have lo := layer_crossings_flats n d
  have hi := layer_crossings_flats n (d+1)
  simp only [Nat.cast_add, Nat.cast_one, Int.add_sub_cancel] at hi
  omega

#print axioms layer_crossings_flats
#print axioms all_layer_difference

end MO515077.Registered
