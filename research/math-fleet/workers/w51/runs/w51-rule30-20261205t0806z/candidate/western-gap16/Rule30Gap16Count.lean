import Rule30Gap16Records
import Rule30Gap16SharpOnset

namespace W51.Gap16Packed.ObservedRecords

open W51.Gap16Packed.Arrival W51.Gap16Packed.ArrivalCertificate

/-- Equality of complete singleton arrival records through age 87,866. -/
theorem collision (a b : Nat) :
    Prefix a b 87866 ↔ a=b ∨ (29466≤a ∧ 29466≤b ∧ a%16=b%16) :=
  Records.collision (by decide) sharp_onset a b

/-- The first 29,482 observers represent every 87,867-bit record exactly once. -/
theorem exact_count (d : Nat) :
    ∃ i : Fin 29482, Prefix i.val d 87866 ∧
      ∀ j : Fin 29482, Prefix j.val d 87866 → j=i := by
  have distinct (a b : Fin 29482) (h : Prefix a.val b.val 87866) : a=b := by
    apply Fin.ext
    obtain eq | ⟨la,lb,md⟩ := (collision _ _).mp h
    · exact eq
    · have := a.isLt
      have := b.isLt
      omega
  obtain ⟨i,hi⟩ : ∃ i : Fin 29482, Prefix i.val d 87866 := by
    by_cases small : d<29482
    · exact ⟨⟨d,small⟩,fun _ _ => rfl⟩
    · let i : Fin 29482 := ⟨29466+(d-29466)%16,by omega⟩
      refine ⟨i,(collision _ _).mpr (Or.inr ⟨?_,by omega,?_⟩)⟩
      · change 29466≤29466+(d-29466)%16
        omega
      · change (29466+(d-29466)%16)%16=d%16
        omega
  refine ⟨i,hi,?_⟩
  intro j hj
  exact distinct j i (fun r hr => (hj r hr).trans (hi r hr).symm)

#print axioms collision
#print axioms exact_count
end W51.Gap16Packed.ObservedRecords
