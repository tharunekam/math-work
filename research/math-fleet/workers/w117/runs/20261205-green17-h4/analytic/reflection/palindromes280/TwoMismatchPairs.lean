import SingleRoster
namespace Green17Mirror280.Single
open Green17Mirror280 Green17Dyadic

def mismatch (r : Fin 278 → Bool) (h : Fin 139) : Prop := bit r h.val ≠ bit r (277-h.val)

private theorem fold_mismatch (r : Fin 278 → Bool) (n : Nat) (hn : n<278)
    (d : bit r n ≠ bit r (277-n)) :
    ∃ h : Fin 139, mismatch r h ∧ (n=h.val ∨ n=277-h.val) := by
  by_cases small : n<139
  · exact ⟨⟨n,small⟩,d,Or.inl rfl⟩
  · let h : Fin 139 := ⟨277-n,by omega⟩
    have back : 277-h.val=n := by dsimp [h];omega
    refine ⟨h,?_,Or.inr back.symm⟩
    intro same
    change bit r h.val=bit r (277-h.val) at same
    rw [back] at same
    exact d same.symm

theorem two_mismatch_pairs (hu : reflected.Unsat) (checked : All keys)
    (r : Fin 278 → Bool) (red : RedFree r) (blue : BlueFree r) (bad : ¬Conclusion r) :
    ∃ p q : Fin 139, p≠q ∧ mismatch r p ∧ mismatch r q := by
  classical
  by_contra none
  by_cases any : ∃h : Fin 139, mismatch r h
  · obtain ⟨h,hh⟩ := any
    apply bad (complete_reduction hu checked r red blue h ?_)
    intro n fit different
    obtain ⟨q,hq,hits⟩ := fold_mismatch r n fit different
    by_cases eq : q=h
    · simpa only [eq] using hits
    · exact False.elim (none ⟨q,h,eq,hq,hh⟩)
  · apply bad (complete_reduction hu checked r red blue 0 ?_)
    intro n fit different
    obtain ⟨q,hq,_⟩ := fold_mismatch r n fit different
    exact False.elim (any ⟨q,hq⟩)

theorem canonical_iff_two (hu : reflected.Unsat) (checked : All keys) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔
    ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
      16 ≤ (redPoints r).card → (redPoints r).card ≤ 140 → r 277=false → r 276=false →
      (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) →
      (∃ p q : Fin 139, p≠q ∧ mismatch r p ∧ mismatch r q) → Conclusion r := by
  constructor
  · intro h r red blue lo hi b p tail _
    exact h r red blue lo hi b p tail
  · intro h r red blue lo hi b p tail
    by_contra bad
    exact bad (h r red blue lo hi b p tail (two_mismatch_pairs hu checked r red blue bad))

#print axioms two_mismatch_pairs
#print axioms canonical_iff_two
end Green17Mirror280.Single
