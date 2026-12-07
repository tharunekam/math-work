import StarBase

namespace E19Star

/-- The selected edge indices are in the 45-bit range and have no shared endpoint. -/
def IsMatching (q : Nat) : Prop :=
  q < 2^45 ∧ ∀ i ∈ pairsOf q, ∀ j ∈ pairsOf q, i ≠ j →
    (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
    (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2

private def choices (x : Nat) (blocked : List Nat) : List Nat :=
  (List.range 45).filter (fun i =>
    decide ((edge i).1 = x ∧ (edge i).1 ∉ blocked ∧ (edge i).2 ∉ blocked))

/-- Process the smallest remaining vertex. Its unmatched branch comes first,
then its possible partners in increasing order of edge index. -/
def enumerate : Nat → Nat → List Nat → List Nat
  | 0, _, _ => [0]
  | fuel+1, x, blocked =>
    enumerate fuel (x+1) blocked ++ (choices x blocked).flatMap (fun j =>
      (enumerate fuel (x+1) ((edge j).2 :: blocked)).map (fun q => q ||| 2^j))

def matchings : List Nat := enumerate 10 0 []

private theorem edge_bounds : ∀ i ∈ List.range 45, (edge i).1 < (edge i).2 ∧ (edge i).2 < 10 := by
  decide +kernel

private theorem pair_range {q i : Nat} (hi : i ∈ pairsOf q) : i ∈ List.range 45 :=
  (List.mem_filter.mp hi).1

/-- Restriction of the original matching to edges having both endpoints still available. -/
private def active (q x : Nat) (blocked : List Nat) (i : Nat) : Prop :=
  i ∈ pairsOf q ∧ x ≤ (edge i).1 ∧ (edge i).1 ∉ blocked ∧ (edge i).2 ∉ blocked

private theorem include_step {q x j : Nat} {blocked : List Nat} (hm : IsMatching q)
    (aj : active q x blocked j) (first : (edge j).1 = x) (i : Nat) :
    active q x blocked i ↔ active q (x+1) ((edge j).2 :: blocked) i ∨ j = i := by
  constructor
  · intro ai
    by_cases eq : i = j
    · exact Or.inr eq.symm
    · have dis := hm.2 i ai.1 j aj.1 eq
      have diff : (edge i).1 ≠ x := first ▸ dis.1
      have low := ai.2.1
      refine Or.inl ⟨ai.1, by omega, ?_, ?_⟩
      · intro hit
        exact (List.mem_cons.mp hit).elim dis.2.1 ai.2.2.1
      · intro hit
        exact (List.mem_cons.mp hit).elim dis.2.2.2 ai.2.2.2
  · rintro (ai | rfl)
    · exact ⟨ai.1, Nat.le_trans (Nat.le_succ _) ai.2.1,
        fun h => ai.2.2.1 (List.mem_cons_of_mem _ h),
        fun h => ai.2.2.2 (List.mem_cons_of_mem _ h)⟩
    · exact aj

private theorem build {q : Nat} (hm : IsMatching q) (fuel x : Nat) (blocked : List Nat)
    (size : x + fuel = 10) :
    ∃ m ∈ enumerate fuel x blocked, ∀ i, m.testBit i = true ↔ active q x blocked i := by
  induction fuel generalizing x blocked with
  | zero =>
    refine ⟨0, by simp [enumerate], ?_⟩
    intro i
    constructor
    · simp
    · intro ai
      have bound := edge_bounds i (pair_range ai.1)
      have lower := ai.2.1
      omega
  | succ fuel ih =>
    have rest : x+1+fuel = 10 := by omega
    by_cases take : ∃ j, active q x blocked j ∧ (edge j).1 = x
    · obtain ⟨j,aj,first⟩ := take
      have choice : j ∈ choices x blocked := List.mem_filter.mpr ⟨pair_range aj.1,
        decide_eq_true ⟨first, aj.2.2.1, aj.2.2.2⟩⟩
      obtain ⟨m,mem,bits⟩ := ih (x+1) ((edge j).2 :: blocked) rest
      refine ⟨m ||| 2^j, List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,choice,
        List.mem_map.mpr ⟨m,mem,rfl⟩⟩), ?_⟩
      intro i
      rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, bits, decide_eq_true_eq]
      exact (include_step hm aj first i).symm
    · obtain ⟨m,mem,bits⟩ := ih (x+1) blocked rest
      refine ⟨m,List.mem_append_left _ mem,?_⟩
      intro i
      rw [bits]
      constructor
      · intro ai
        exact ⟨ai.1,Nat.le_trans (Nat.le_succ _) ai.2.1, ai.2.2⟩
      · intro ai
        have ne : (edge i).1 ≠ x := fun eq => take ⟨i,ai,eq⟩
        have lower := ai.2.1
        exact ⟨ai.1,by omega,ai.2.2⟩

theorem matching_mem {q : Nat} (h : IsMatching q) : q ∈ matchings := by
  obtain ⟨m,mem,bits⟩ := build h 10 0 [] (by decide)
  have eq : m = q := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [bits]
    constructor
    · intro hi
      exact (List.mem_filter.mp hi.1).2
    · intro hi
      have lt : i < 45 := by
        apply Classical.byContradiction
        intro no
        have small := Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt no))
        simp [Nat.testBit_lt_two_pow small] at hi
      exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr lt,hi⟩, Nat.zero_le _, by simp, by simp⟩
  exact eq ▸ mem

end E19Star
