import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace E19FreshMatching

abbrev Family (α : Type*) := Finset (Finset α)

def Proper {α : Type*} [DecidableEq α] (k : Nat) (L : Family α) : Prop :=
  ∃ c : L → Fin k, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Any family of pairwise disjoint new blocks uses one fresh color.
Extra blocks in the old family may be discarded. -/
theorem extend {α : Type*} [DecidableEq α] {k : Nat} {old L : Family α}
    (painted : Proper k old)
    (matching : ∀ A ∈ L, A ∉ old → ∀ B ∈ L, B ∉ old → A ≠ B → ¬ (A ∩ B).Nonempty) :
    Proper (k+1) L := by
  classical
  obtain ⟨paint,proper⟩ := painted
  let color (A : L) : Fin (k+1) :=
    if h : A.val ∈ old then (paint ⟨A.val,h⟩).castSucc else Fin.last k
  have spare (x : Fin k) : x.castSucc ≠ Fin.last k :=
    fun h => (Nat.ne_of_lt x.isLt) (congrArg Fin.val h)
  refine ⟨color,?_⟩
  intro A B diff overlap same
  by_cases ha : A.val ∈ old
  · by_cases hb : B.val ∈ old
    · simp only [color,dif_pos ha,dif_pos hb] at same
      have ne : (⟨A.val,ha⟩ : old) ≠ ⟨B.val,hb⟩ :=
        fun h => diff (Subtype.ext (congrArg (Subtype.val : old → _) h))
      exact proper _ _ ne overlap (Fin.castSucc_injective _ same)
    · simp only [color,dif_pos ha,dif_neg hb] at same
      exact spare _ same
  · by_cases hb : B.val ∈ old
    · simp only [color,dif_neg ha,dif_pos hb] at same
      exact spare _ same.symm
    · exact matching A.val A.property ha B.val B.property hb
        (fun h => diff (Subtype.ext h)) overlap

/-- It suffices to color the original blocks outside a matching. -/
theorem restore {α : Type*} [DecidableEq α] {k : Nat} (L removed : Family α)
    (painted : Proper k (L \ removed))
    (matching : ∀ A ∈ removed, ∀ B ∈ removed, A ≠ B → ¬ (A ∩ B).Nonempty) :
    Proper (k+1) L := by
  apply extend painted
  intro A ha oldA B hb oldB ne meet
  have inA : A ∈ removed := by
    by_contra absent
    exact oldA (Finset.mem_sdiff.mpr ⟨ha,absent⟩)
  have inB : B ∈ removed := by
    by_contra absent
    exact oldB (Finset.mem_sdiff.mpr ⟨hb,absent⟩)
  exact matching A inA B inB ne meet

end E19FreshMatching
#print axioms E19FreshMatching.extend
#print axioms E19FreshMatching.restore
