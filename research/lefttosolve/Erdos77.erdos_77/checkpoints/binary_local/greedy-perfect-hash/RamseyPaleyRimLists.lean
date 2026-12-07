prelude
import RamseyPaleyHashIndexed
import RamseyPaleyPatternUnion

namespace Erdos77PaleyRimLists

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyQuotient
open Erdos77PaleyIndexed Erdos77PaleyPerfectHash Erdos77PaleyPatternUnion

abbrev Message (m n : Nat) := Fin m × (Fin n → Fin 5)

def encode {m n : Nat} (H : Fin m → Fin n → Fin 5) (x : Message m n) :
    Fin n ⊕ Fin n → Fin 5
  | .inl j => x.2 j
  | .inr j => 2*x.2 j+H x.1 j

private theorem cancel : ∀ a b c : Fin 5, 2*a+b=2*a+c → b=c := by decide +kernel

/-- The five-perfect encoder is injective before introducing the actual graph
representatives. Every coordinate is one of the five pentagon letters. -/
theorem encode_injective {m n : Nat} (hm : 5≤m) (H : Fin m → Fin n → Fin 5)
    (perfect : FivePerfect H) : Function.Injective (encode H) := by
  intro x y eq
  have data : x.2=y.2 := funext (fun j => congrFun eq (.inl j))
  apply Prod.ext _ data
  apply hash_injective hm H perfect
  funext j
  have h : 2*x.2 j+H x.1 j=2*y.2 j+H y.1 j := congrFun eq (.inr j)
  rw [data] at h
  exact cancel _ _ _ h

private theorem rim_old : ∀ p : Fin 7, ∀ x : Fin 5, small p x.val →
    inRow (oldCover p) x=true := by
  unfold small inRow
  rw [exact_actual_rows]
  decide +kernel

/-- The same encoder has list bound four against the quotient's seven actual
row classes even when its ambient word type allows the two isolated letters. -/
theorem rim_four {m n : Nat} (H : Fin m → Fin n → Fin 5) (perfect : FivePerfect H)
    (I : Fin n ⊕ Fin n → Fin 7) (f : Fin 5 → Message m n) (hf : Function.Injective f) :
    ¬ (∀ v i, small (I i) ((encode H (f v) i).val)) := by
  intro box
  apply no_five_in_witness_product H perfect (fun j => oldCover (I (.inl j)))
    (fun j => oldCover (I (.inr j))) f _ (fun _ _ h => hf h)
  intro v j
  apply Bool.and_eq_true_iff.mpr
  exact ⟨rim_old _ _ (box v (.inl j)),rim_old _ _ (box v (.inr j))⟩

end Erdos77PaleyRimLists

#print axioms Erdos77PaleyRimLists.encode_injective
#print axioms Erdos77PaleyRimLists.rim_four
