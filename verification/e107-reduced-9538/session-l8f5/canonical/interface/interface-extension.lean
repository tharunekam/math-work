/-
Canonical standard-type interface, sess-20261211-2248-l8f5.
The original registered parent, geometric obstruction, W9061580/W9061629,
b95b, 92ea, a639, selection, classification, solver and certificate authors
retain their credit. Session3823 supplied the conditional semantic reduction;
session7759 identified the public-interface requirement and assembled the
separate Init-only case bank. This extension proves a change of presentation
of the original semantic predicate, without assuming any case refutation.
-/

private def rawMaskStepL8f5 (acc : Fleet107.Clause) (l : Nat) : Fleet107.Clause :=
  let bit := (1 : Nat) <<< (l / 2)
  if l % 2 = 0 then ⟨acc.pos ||| bit, acc.neg⟩
  else ⟨acc.pos, acc.neg ||| bit⟩

private theorem rawMaskStepL8f5_holds
    (acc : Fleet107.Clause) (l : Nat) (v : Nat → Bool) :
    (rawMaskStepL8f5 acc l).Holds v ↔
      acc.Holds v ∨ v (l / 2) = (l % 2 == 0) := by
  by_cases even : l % 2 = 0
  · have parity : (l % 2 == 0) = true := by simp [even]
    rw [rawMaskStepL8f5, if_pos even, parity]
    constructor
    · rintro ⟨j, h | h⟩
      · have bits : acc.pos.testBit j = true ∨ l / 2 = j := by
          simpa only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
            Bool.or_eq_true, decide_eq_true_eq] using h.1
        rcases bits with old | rfl
        · exact Or.inl ⟨j, Or.inl ⟨old, h.2⟩⟩
        · exact Or.inr h.2
      · exact Or.inl ⟨j, Or.inr h⟩
    · rintro (h | h)
      · obtain ⟨j, h | h⟩ := h
        · exact ⟨j, Or.inl ⟨by simp [h.1], h.2⟩⟩
        · exact ⟨j, Or.inr h⟩
      · exact ⟨l / 2, Or.inl ⟨by simp [Nat.one_shiftLeft], h⟩⟩
  · have parity : (l % 2 == 0) = false := by simp [even]
    rw [rawMaskStepL8f5, if_neg even, parity]
    constructor
    · rintro ⟨j, h | h⟩
      · exact Or.inl ⟨j, Or.inl h⟩
      · have bits : acc.neg.testBit j = true ∨ l / 2 = j := by
          simpa only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
            Bool.or_eq_true, decide_eq_true_eq] using h.1
        rcases bits with old | rfl
        · exact Or.inl ⟨j, Or.inr ⟨old, h.2⟩⟩
        · exact Or.inr h.2
    · rintro (h | h)
      · obtain ⟨j, h | h⟩ := h
        · exact ⟨j, Or.inl h⟩
        · exact ⟨j, Or.inr ⟨by simp [h.1], h.2⟩⟩
      · exact ⟨l / 2, Or.inr ⟨by simp [Nat.one_shiftLeft], h⟩⟩

private theorem rawMaskFoldL8f5_holds
    (xs : List Nat) (acc : Fleet107.Clause) (v : Nat → Bool) :
    (xs.foldl rawMaskStepL8f5 acc).Holds v ↔
      acc.Holds v ∨ ∃ l ∈ xs, v (l / 2) = (l % 2 == 0) := by
  induction xs generalizing acc with
  | nil => simp
  | cons l xs ih =>
    rw [List.foldl_cons, ih, rawMaskStepL8f5_holds]
    constructor
    · rintro ((h | h) | ⟨a, ha, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨l, by simp, h⟩
      · exact Or.inr ⟨a, by simp [ha], hv⟩
    · rintro (h | ⟨a, ha, hv⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp ha with ha | ha
        · subst a
          exact Or.inl (Or.inr hv)
        · exact Or.inr ⟨a, ha, hv⟩

private theorem maskClause_holds_rawL8f5 (xs : Array Nat) (v : Nat → Bool) :
    (OMA.E107TraceSolver.maskClause xs).Holds v ↔
      ∃ l ∈ xs.toList, v (l / 2) = (l % 2 == 0) := by
  change (xs.foldl rawMaskStepL8f5 (⟨0, 0⟩ : Fleet107.Clause)).Holds v ↔ _
  rw [← Array.foldl_toList, rawMaskFoldL8f5_holds]
  simp [Fleet107.Clause.Holds]

private theorem caseValid_rawL8f5 (i : Nat) (v : Nat → Bool) :
    Fleet107.Valid v
        (OMA.E107TraceSolver.caseDB OMA.E107CompactProof.selectedBase
          (E107Copy91.unitsAt i)) ↔
      ((∀ j : Nat, j < 9538 →
          ∃ l ∈ (E107PackedRawB95b.rawRow j).toList,
            v (l / 2) = (l % 2 == 0)) ∧
       ∀ l ∈ E107Copy91.unitsAt i, v (l / 2) = (l % 2 == 0)) := by
  constructor
  · intro valid
    constructor
    · intro j hj
      apply (maskClause_holds_rawL8f5 (E107PackedRawB95b.rawRow j) v).mp
      change (OMA.E107CompactProof.packedClause j).Holds v
      apply valid (OMA.E107CompactProof.packedClause j)
      simp only [OMA.E107TraceSolver.caseDB, Array.mem_append]
      apply Or.inl
      apply Array.mem_toList_iff.mp
      rw [← OMA.E107CompactProof.packedRows_eq]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    · intro l hl
      have held : (OMA.E107TraceSolver.maskClause #[l]).Holds v := by
        apply valid (OMA.E107TraceSolver.maskClause #[l])
        simp only [OMA.E107TraceSolver.caseDB, Array.mem_append,
          List.mem_toArray, List.mem_map]
        exact Or.inr ⟨l, hl, rfl⟩
      simpa using (maskClause_holds_rawL8f5 #[l] v).mp held
  · rintro ⟨rows, units⟩ c hc
    simp only [OMA.E107TraceSolver.caseDB, Array.mem_append,
      List.mem_toArray, List.mem_map] at hc
    rcases hc with base | ⟨l, hl, rfl⟩
    · have member : c ∈ OMA.E107CompactProof.selectedBase.toList :=
        Array.mem_toList_iff.mpr base
      rw [← OMA.E107CompactProof.packedRows_eq] at member
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
      change (OMA.E107TraceSolver.maskClause (E107PackedRawB95b.rawRow j)).Holds v
      exact (maskClause_holds_rawL8f5 (E107PackedRawB95b.rawRow j) v).mpr
        (rows j (List.mem_range.mp hj))
    · exact (maskClause_holds_rawL8f5 #[l] v).mpr ⟨l, by simp, units l hl⟩

/-- The original semantic case predicate expressed entirely using standard
data on the right. The two equality premises identify the exact original
packed basis and word table; they assume no refutation or checker result. -/
theorem refuted_iff_raw
    (i p : Nat) (ws : Array Nat)
    (hp : p = E107PackedRawB95b.packed)
    (hws : ws = E107Copy91.validWords) :
    E107Copy91.Refuted i ↔
      (let rawClause : Nat → Array Nat := fun j =>
        if j < 9538 then
          let z := (p >>> (38 * j)) &&& 274877906943
          let a := (z >>> 2) &&& 4095
          let b := (z >>> 14) &&& 4095
          let c := (z >>> 26) &&& 4095
          match z % 4 with
          | 1 => #[a]
          | 2 => #[a, b]
          | 3 => #[a, b, c]
          | _ => #[]
        else #[]
       let word := ws[i]?.getD 0
       let units : List Nat :=
         [if word.testBit 0 then 2 else 3,
          if word.testBit 1 then 212 else 213,
          if word.testBit 2 then 394 else 395,
          if word.testBit 3 then 550 else 551,
          if word.testBit 4 then 682 else 683,
          if word.testBit 5 then 792 else 793,
          if word.testBit 6 then 882 else 883,
          if word.testBit 7 then 954 else 955,
          if word.testBit 8 then 1010 else 1011,
          if word.testBit 9 then 1052 else 1053,
          if word.testBit 10 then 1082 else 1083,
          if word.testBit 11 then 1102 else 1103,
          if word.testBit 12 then 1114 else 1115,
          if word.testBit 13 then 1120 else 1121]
       ∀ v : Nat → Bool,
         ¬ ((∀ j : Nat, j < 9538 →
               ∃ l ∈ (rawClause j).toList, v (l / 2) = (l % 2 == 0)) ∧
            ∀ l ∈ units, v (l / 2) = (l % 2 == 0))) := by
  subst p
  subst ws
  change E107Copy91.Refuted i ↔
    ∀ v : Nat → Bool,
      ¬ ((∀ j : Nat, j < 9538 →
            ∃ l ∈ (E107PackedRawB95b.rawRow j).toList,
              v (l / 2) = (l % 2 == 0)) ∧
         ∀ l ∈ E107Copy91.unitsAt i, v (l / 2) = (l % 2 == 0))
  constructor
  · intro refuted v valid
    exact refuted v ((caseValid_rawL8f5 i v).mpr valid)
  · intro refuted v valid
    exact refuted v ((caseValid_rawL8f5 i v).mp valid)

