import SparseNineTerminalCore
import SparseCircleRestriction
import AllActualExclusions

namespace Erdos132.SparseNineTerminals.Physical
open Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue

def table (word : Nat) : Colouring 9 5 := fun i j =>
  ⟨edge word i j,Nat.mod_lt _ (by decide)⟩

private theorem swapped (w : Nat) (a b : Fin 9) : table w a b = table w b a := by
  apply Fin.ext
  simp [table,edge,position,min_comm,max_comm]

private theorem label_table (w : Nat) (a b : Fin 9) : label (table w) a b = table w a b := by
  by_cases h : a≤b
  · simp only [label,min_eq_left h,max_eq_right h]
  · have h' := (lt_of_not_ge h).le
    simpa only [label,min_eq_right h',max_eq_left h'] using swapped w b a

private theorem of_circle {word : Nat} {v : Fin 5 → Fin 9}
    (inj : ∀ i j, v i=v j → i=j) (circ : Circle word v) : ¬ Realizable (table word) := by
  rcases circ with ⟨a3,a4,b3,b4⟩
  apply SparseCircleRestriction.no_column (table word) ⟨v,fun {_ _} h => inj _ _ h⟩
  all_goals simp only [label_table]
  · exact Fin.ext a3
  · exact Fin.ext a4
  · exact Fin.ext b3
  · exact Fin.ext b4

private theorem of_fits {word shape : Nat} {v : Fin 5 → Fin 9} {c : Nat → Nat}
    (small : Colouring 5 4) (inj : ∀ i j, v i=v j → i=j) (fit : Fits word shape v c)
    (used : ∀ j : Fin 4, ∃ a b : Fin 5, a<b ∧ fourColour shape a b = j.val)
    (matches : ∀ a b : Fin 5, a<b → (small a b).val=fourColour shape a b)
    (no : ¬ Realizable small) : ¬ Realizable (table word) := by
  rcases fit with ⟨palette,edges⟩
  have bounded (j : Fin 4) : c j.val < 5 := by
    obtain ⟨a,b,lt,col⟩ := used j
    have eq := edges a b lt
    rw [col] at eq
    rw [←eq]
    exact Nat.mod_lt _ (by decide)
  let perm (j : Fin 4) : Fin 5 := ⟨c j.val,bounded j⟩
  have pinj : Function.Injective perm := fun {i j} eq => palette i j (congrArg Fin.val eq)
  have normalized (a b : Fin 5) (lt : a<b) : table word (v a) (v b) = perm (small a b) := by
    apply Fin.ext
    change edge word (v a) (v b) = c (small a b).val
    rw [matches a b lt]
    exact edges a b lt
  refine forbidden_subpattern ?_ no
  refine ⟨⟨v,fun {_ _} h => inj _ _ h⟩,⟨perm,pinj⟩,?_⟩
  intro a b ne
  change label (table word) (v a) (v b) = perm (label small a b)
  rw [label_table]
  rcases lt_or_gt_of_ne ne with lt | gt
  · simpa only [label,min_eq_left lt.le,max_eq_right lt.le] using normalized a b lt
  · rw [swapped word (v a) (v b)]
    simpa only [label,min_eq_right gt.le,max_eq_left gt.le] using normalized b a gt

set_option maxRecDepth 10000
set_option maxHeartbeats 0
private theorem first_size : sites (109 : Id)=5 := by decide
private theorem second_size : sites (151 : Id)=5 := by decide
private theorem first_forbidden : ¬ Realizable (packed 5 (codes (109 : Id))) := by
  simpa only [first_size] using AlgebraicCatalogue.excluded_unrealizable (109 : Id) (by decide)
private theorem second_forbidden : ¬ Realizable (packed 5 (codes (151 : Id))) := by
  simpa only [second_size] using AlgebraicCatalogue.excluded_unrealizable (151 : Id) (by decide)

theorem witness_impossible (r : Row) (h : Witness r) : ¬ Realizable (table r.word) := by
  rcases h with ⟨inj, ⟨_,circle⟩ | ⟨_,first⟩ | ⟨_,second⟩⟩
  · exact of_circle inj circle
  · exact of_fits (packed 5 (codes (109 : Id))) inj first (by decide +kernel)
      (by decide +kernel) first_forbidden
  · exact of_fits (packed 5 (codes (151 : Id))) inj second (by decide +kernel)
      (by decide +kernel) second_forbidden

end Erdos132.SparseNineTerminals.Physical
#print axioms Erdos132.SparseNineTerminals.Physical.witness_impossible
