import FormalConjecturesUtil
import Mathlib.Data.List.Nodup

/-! Gluing a Sidon set of regular marks to checked exceptional pair sums. -/

namespace W96ExceptionalPairs

def pairSum (p : ℕ × ℕ) : ℕ := p.1 + p.2

/-- The list covers each canonically ordered pair from the full set with at least
one nonregular mark. Unique list sums and exclusion of regular representations
then certify the full Sidon property. The weak order includes doubles. -/
theorem sidon_of_exceptional_sums {S R : Set ℕ} {rows : List (ℕ × ℕ)}
    (regular : IsSidon R)
    (cover : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → ¬ (a ∈ R ∧ b ∈ R) → (a, b) ∈ rows)
    (uniqueSums : (rows.map pairSum).Nodup)
    (noRegular : ∀ p ∈ rows, ∀ a ∈ R, ∀ b ∈ R, pairSum p ≠ a + b) :
    IsSidon S := by
  have injective := (List.nodup_map_iff_inj_on (List.Nodup.of_map pairSum uniqueSums)).mp uniqueSums
  have ordered {a b c d : ℕ} (ha : a ∈ S) (hc : c ∈ S) (hb : b ∈ S) (hd : d ∈ S)
      (hac : a ≤ c) (hbd : b ≤ d) (eqn : a + c = b + d) : a = b ∧ c = d := by
    by_cases leftReg : a ∈ R ∧ c ∈ R
    · by_cases rightReg : b ∈ R ∧ d ∈ R
      · rcases regular a leftReg.1 b rightReg.1 c leftReg.2 d rightReg.2 eqn with h | ⟨h₁, h₂⟩
        · exact h
        · exact ⟨by omega, by omega⟩
      · have mem := cover b hb d hd hbd rightReg
        exact (noRegular _ mem a leftReg.1 c leftReg.2 eqn.symm).elim
    · have leftMem := cover a ha c hc hac leftReg
      by_cases rightReg : b ∈ R ∧ d ∈ R
      · exact (noRegular _ leftMem b rightReg.1 d rightReg.2 eqn).elim
      · have rightMem := cover b hb d hd hbd rightReg
        have same : (a, c) = (b, d) := injective _ leftMem _ rightMem eqn
        exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩
  intro a ha b hb c hc d hd eqn
  rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
  · exact Or.inl (ordered ha hc hb hd hac hbd eqn)
  · exact Or.inr (ordered ha hc hd hb hac hdb (by omega))
  · have h := ordered hc ha hb hd hca hbd (by omega)
    exact Or.inr ⟨h.2, h.1⟩
  · have h := ordered hc ha hd hb hca hdb (by omega)
    exact Or.inl ⟨h.2, h.1⟩

/-- Generate just the pairs containing an exceptional mark. Mixed pairs are
normalized, and each exceptional row includes its own diagonal. -/
def exceptionalPairs (regular exceptional : List ℕ) : List (ℕ × ℕ) :=
  exceptional.flatMap fun x =>
    (regular.map fun y => (min x y, max x y)) ++
      ((exceptional.filter fun y => decide (x ≤ y)).map (Prod.mk x))

theorem exceptionalPairs_cover {regular exceptional : List ℕ} {a b : ℕ}
    (ha : a ∈ regular ∨ a ∈ exceptional) (hb : b ∈ regular ∨ b ∈ exceptional)
    (hle : a ≤ b) (nonregular : ¬ (a ∈ regular ∧ b ∈ regular)) :
    (a, b) ∈ exceptionalPairs regular exceptional := by
  apply List.mem_flatMap.mpr
  rcases ha with har | hae <;> rcases hb with hbr | hbe
  · exact (nonregular ⟨har, hbr⟩).elim
  · refine ⟨b, hbe, List.mem_append.mpr (Or.inl ?_)⟩
    exact List.mem_map.mpr ⟨a, har, by simp [min_eq_right hle, max_eq_left hle]⟩
  · refine ⟨a, hae, List.mem_append.mpr (Or.inl ?_)⟩
    exact List.mem_map.mpr ⟨b, hbr, by simp [min_eq_left hle, max_eq_right hle]⟩
  · refine ⟨a, hae, List.mem_append.mpr (Or.inr ?_)⟩
    exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hbe, decide_eq_true hle⟩, rfl⟩

/-- A permutation certificate for the merged rows and increasing evaluated sums
provide the coverage and injectivity required by the gluing theorem. -/
theorem sidon_of_sorted_rows (regular exceptional : List ℕ) (rows : List (ℕ × ℕ))
    (hR : IsSidon {x : ℕ | x ∈ regular})
    (permuted : rows.Perm (exceptionalPairs regular exceptional))
    (increasing : (rows.map pairSum).Pairwise (· < ·))
    (noRegular : ∀ p ∈ rows, ∀ a ∈ regular, ∀ b ∈ regular, pairSum p ≠ a + b) :
    IsSidon {x : ℕ | x ∈ regular ∨ x ∈ exceptional} := by
  refine sidon_of_exceptional_sums (rows := rows) hR ?_ ?_ noRegular
  · intro a ha b hb hab h
    exact permuted.mem_iff.mpr (exceptionalPairs_cover ha hb hab h)
  · exact increasing.imp (fun h => Nat.ne_of_lt h)

end W96ExceptionalPairs
