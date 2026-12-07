import RamseyPaleyPerfectHashExistence
import RamseyPaleyHashFour
import RamseyPaleyRimLists

namespace Erdos77PaleyRimLists

open Erdos77PaleyPerfectHash Erdos77PaleyIndexed

private theorem checksum_cancel : ∀ a b c : Fin 5, 2*a+b=2*a+c → b=c := by decide +kernel

/-- The first-moment hash construction works at every length. Below five rows,
injective constant columns serve whenever a coordinate exists, and the empty
word length has a singleton family. -/
theorem at_every_length (n : ℕ) : ∃ H : Fin (hashRows n) → Fin n → Fin 5,
    FivePerfect H ∧ Function.Injective (encode H) := by
  by_cases big : 5 ≤ hashRows n
  · have pos : n≠0 := by
      intro h
      subst n
      exact (by decide : ¬ 5 ≤ hashRows 0) big
    obtain ⟨H,hH⟩ := perfect_exists (hashRows n) n (sample_count_small pos)
    exact ⟨H,hH,encode_injective big H hH⟩
  · let H := fun (a : Fin (hashRows n)) (_ : Fin n) => (⟨a.val,by omega⟩ : Fin 5)
    refine ⟨H,?_,?_⟩
    · intro f inj
      have bound := Fintype.card_le_of_injective f (fun _ _ h => inj _ _ h)
      simp only [Fintype.card_fin] at bound
      exact (big bound).elim
    · intro x y eq
      have data : x.2=y.2 := funext (fun j => congrFun eq (.inl j))
      apply Prod.ext _ data
      by_cases hz : n=0
      · have hr : hashRows n=1 := hz ▸ (by decide : hashRows 0=1)
        apply Fin.ext
        have hx := x.1.isLt
        have hy := y.1.isLt
        omega
      · let j : Fin n := ⟨0,by omega⟩
        have h : 2*x.2 j+H x.1 j=2*y.2 j+H y.1 j := congrFun eq (.inr j)
        rw [data] at h
        exact Fin.ext (congrArg (fun v : Fin 5 => v.val) (checksum_cancel _ _ _ h))

end Erdos77PaleyRimLists

#print axioms Erdos77PaleyRimLists.at_every_length
