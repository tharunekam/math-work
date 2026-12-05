import W96AffineFieldGraph

/-! Linear certificates for all pairs having an exceptional endpoint. Integer
sum keys are strictly ordered. A pair supplies its key index and smaller mark. -/

namespace W96IndexedExceptions

open W96AffineFieldGraph

def adjacent (key : ℕ → ℕ) (i : ℕ) : Bool := decide (key i < key (i + 1))

theorem strict_of_adjacent {m : ℕ} (key : ℕ → ℕ)
    (ordered : BlockTrue (adjacent key) 0 m) :
    StrictMono (fun i : Fin (m + 1) => key i.val) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact of_decide_eq_true (ordered i.val (Nat.zero_le _) i.isLt)

def pairOK (n last : ℕ) (input exceptional rank key lower : ℕ → ℕ) (reject : ℕ → Bool)
    (e i : ℕ) : Bool :=
  let j := rank (e * n + i)
  let a := exceptional e
  let b := input i
  decide (j ≤ last ∧ key j = a + b ∧ lower j = min a b) && reject (a + b)

/-- The index assigned to a pair can repeat only for the same unordered pair.
Rows include every input mark, so two exceptional endpoints may be visited in
both orders without any deduplication assumption. -/
theorem sidon_checked {n ne last : ℕ} (input exceptional rank key lower : ℕ → ℕ)
    (reject : ℕ → Bool) (R : Set ℕ) (regular : IsSidon R)
    (cover : ∀ x ∈ (List.range n).map input, x ∈ R ∨ x ∈ (List.range ne).map exceptional)
    (noRegular : ∀ t, reject t = true → ∀ x ∈ R, ∀ y ∈ R, t ≠ x + y)
    (ordered : BlockTrue (adjacent key) 0 last)
    (rows : ∀ e : Fin ne, BlockTrue (pairOK n last input exceptional rank key lower reject e.val) 0 n) :
    IsSidon {x : ℕ | x ∈ (List.range n).map input} := by
  have row {a b : ℕ} (ha : a ∈ (List.range ne).map exceptional)
      (hb : b ∈ (List.range n).map input) :
      ∃ j : Fin (last + 1), key j.val = a + b ∧ lower j.val = min a b ∧ reject (a + b) = true := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    let j := rank (e * n + i)
    have h := rows ⟨e, List.mem_range.mp he⟩ i (Nat.zero_le _) (List.mem_range.mp hi)
    have facts : (j ≤ last ∧ key j = exceptional e + input i ∧ lower j = min (exceptional e) (input i)) ∧
        reject (exceptional e + input i) = true := by
      simpa [pairOK, j] using h
    exact ⟨⟨j, Nat.lt_succ_of_le facts.1.1⟩, facts.1.2.1, facts.1.2.2, facts.2⟩
  have get {a b : ℕ} (ha : a ∈ (List.range n).map input) (hb : b ∈ (List.range n).map input)
      (outside : ¬ (a ∈ R ∧ b ∈ R)) :
      ∃ j : Fin (last + 1), key j.val = a + b ∧ lower j.val = min a b ∧ reject (a + b) = true := by
    by_cases ar : a ∈ R
    · have be := (cover b hb).resolve_left (fun br => outside ⟨ar, br⟩)
      rw [Nat.add_comm a b, min_comm a b]
      exact row be ha
    · exact row ((cover a ha).resolve_left ar) hb
  intro a ha b hb c hc d hd eqn
  by_cases ar : a ∈ R ∧ c ∈ R
  · by_cases br : b ∈ R ∧ d ∈ R
    · exact regular a ar.1 b br.1 c ar.2 d br.2 eqn
    · obtain ⟨_, _, _, rejected⟩ := get hb hd br
      exact (noRegular _ rejected a ar.1 c ar.2 eqn.symm).elim
  · obtain ⟨i, ki, li, ri⟩ := get ha hc ar
    by_cases br : b ∈ R ∧ d ∈ R
    · exact (noRegular _ ri b br.1 d br.2 eqn).elim
    · obtain ⟨j, kj, lj, _⟩ := get hb hd br
      have same : i = j := (strict_of_adjacent key ordered).injective (ki.trans (eqn.trans kj.symm))
      have low : min a c = min b d := li.symm.trans ((congrArg (fun t : Fin (last + 1) => lower t.val) same).trans lj)
      rcases le_total a c with ac | ca <;> rcases le_total b d with bd | db
      · rw [min_eq_left ac, min_eq_left bd] at low
        exact Or.inl ⟨low, by omega⟩
      · rw [min_eq_left ac, min_eq_right db] at low
        exact Or.inr ⟨low, by omega⟩
      · rw [min_eq_right ca, min_eq_left bd] at low
        exact Or.inr ⟨by omega, low⟩
      · rw [min_eq_right ca, min_eq_right db] at low
        exact Or.inl ⟨by omega, low⟩

end W96IndexedExceptions
