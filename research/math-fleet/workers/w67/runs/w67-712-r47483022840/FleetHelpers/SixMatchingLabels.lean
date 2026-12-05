import FleetHelpers.SixColorIsomorphism

namespace FleetHelpers.SixMatchingLabels
open FleetHelpers.SixColorMasks

def valid (g : Fin 6 → Fin 6) : Prop := ∀ i, g i≠i ∧ g (g i)=i
instance (g : Fin 6 → Fin 6) : Decidable (valid g) := by unfold valid; infer_instance

def Aligns (g : Fin 6 → Fin 6) (w : Nat) : Prop :=
  (∀ i j : Fin 6, relabel w i=relabel w j → i=j) ∧
  (∀ j : Fin 6, ∃ i : Fin 6, relabel w i=j) ∧
  ∀ i j : Fin 6, g i=j ↔ i≠j ∧ (relabel w i).val/2=(relabel w j).val/2
instance (g : Fin 6 → Fin 6) (w : Nat) : Decidable (Aligns g w) := by unfold Aligns; infer_instance

def words : List Nat := [181896,178312,120968,181840,178256,120912,180944,176912,119568,170192,169744,105232,55504,55056,47888]

def table (a b c d e f i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def accepts (g : Fin 6 → Fin 6) : Bool :=
  !(decide (valid g)) || words.any (fun w => decide (Aligns g w))

def checked (a : Fin 6) : Prop :=
  ∀ b c d e f : Fin 6, accepts (table a b c d e f)=true
instance (a : Fin 6) : Decidable (checked a) := by unfold checked; infer_instance

end FleetHelpers.SixMatchingLabels
