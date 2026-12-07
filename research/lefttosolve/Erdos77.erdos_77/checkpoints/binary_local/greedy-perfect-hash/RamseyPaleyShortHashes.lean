prelude
import RamseyPaleyRimLists
import RamseyPaleyHashFour
import Init.Data.List.Perm
import Init.Data.List.Nat.Pairwise

namespace Erdos77PaleyShortHashes

open Erdos77PaleyPerfectHash Erdos77PaleyRimLists

private theorem card_le (m : Nat) (f : Fin 5 → Fin m)
    (hf : ∀ a b, f a=f b → a=b) : 5≤m := by
  have hn : ((List.finRange 5).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 5).imp (fun h he => h (hf _ _ he)))
  have sub : (List.finRange 5).map f ⊆ List.finRange m := fun x _ => List.mem_finRange x
  simpa using hn.length_le_of_subset sub

private theorem cancel : ∀ a b c : Fin 5, 2*a+b=2*a+c → b=c := by decide +kernel

/-- Below five rows the five-row condition is vacuous. The encoder is still
injective: nonempty words record the row, and the zero-length family is a singleton. -/
theorem small (n : Nat) (short : hashRows n < 5) :
    ∃ H : Fin (hashRows n) → Fin n → Fin 5,
      FivePerfect H ∧ Function.Injective (encode H) := by
  let H := fun (a : Fin (hashRows n)) (_ : Fin n) => (⟨a.val,by omega⟩ : Fin 5)
  refine ⟨H,?_,?_⟩
  · intro f hf
    have b := card_le _ f hf
    omega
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
      exact Fin.ext (congrArg (fun v : Fin 5 => v.val) (cancel _ _ _ h))

/-- Plugging the finite first-moment existence theorem into the small-row case
supplies an injective four-list encoder at every natural word-pair length. -/
theorem all_of_first_moment
    (existence : ∀ m n : Nat, m^5*601^n<625^n →
      ∃ H : Fin m → Fin n → Fin 5, FivePerfect H) (n : Nat) :
    ∃ H : Fin (hashRows n) → Fin n → Fin 5,
      FivePerfect H ∧ Function.Injective (encode H) := by
  by_cases big : 5≤hashRows n
  · have pos : n≠0 := by
      intro hz
      subst n
      exact (by decide : ¬5≤hashRows 0) big
    obtain ⟨H,hH⟩ := existence _ _ (sample_count_small pos)
    exact ⟨H,hH,encode_injective big H hH⟩
  · exact small n (by omega)

end Erdos77PaleyShortHashes
#print axioms Erdos77PaleyShortHashes.small

#print axioms Erdos77PaleyShortHashes.all_of_first_moment
