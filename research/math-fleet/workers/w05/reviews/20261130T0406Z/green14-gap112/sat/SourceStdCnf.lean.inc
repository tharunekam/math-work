private abbrev SourceSatClause := Std.Sat.CNF.Clause Nat

private def sourceTautology : SourceSatClause := [(0, true), (0, false)]

private theorem sourceTautology_sat (c : Nat → Bool) : sourceTautology.eval c = true := by
  cases h : c 0 <;> simp [sourceTautology, Std.Sat.CNF.Clause.eval, h]

private theorem sourceLiteral_sat {cl : SourceSatClause} {c : Nat → Bool}
    {p : Nat} {b : Bool} (h : (p,b) ∈ cl) (v : c p = b) : cl.eval c = true := by
  exact List.any_eq_true.mpr ⟨(p,b), h, by simp [v]⟩

private def sourceStdNegative (s : State) (a d : Nat) : SourceSatClause :=
  if 0 < d ∧ a+2*d < board then
    (List.range 3).filterMap fun t =>
      let p := a+t*d
      if s.doubled.testBit (stride*(2*p)) = true then none else some (p,false)
  else sourceTautology

private theorem sourceStdNegative_sat {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (hr : NoRedTriples c) (a d : Nat) :
    (sourceStdNegative s a d).eval c = true := by
  by_cases bound : 0 < d ∧ a+2*d < board
  · rw [sourceStdNegative, if_pos bound]
    apply Classical.byContradiction
    intro bad
    have red (t : Nat) (ht : t < 3) : c (a+t*d) = true := by
      by_cases fixed : s.doubled.testBit (stride*(2*(a+t*d))) = true
      · have le : t*d ≤ 2*d := Nat.mul_le_mul_right _ (by omega)
        apply (sourceAtom_iff hc (by omega : a+t*d < board)).mp
        simp [sourceAtom, fixed, SourceForm.holds]
      · cases color : c (a+t*d) with
        | true => rfl
        | false =>
          apply False.elim
          apply bad (sourceLiteral_sat ?_ color)
          exact List.mem_filterMap.mpr ⟨t, List.mem_range.mpr ht, by simp [fixed]⟩
    exact hr a d bound.1 bound.2 ⟨by simpa using red 0 (by decide),
      by simpa using red 1 (by decide), red 2 (by decide)⟩
  · rw [sourceStdNegative, if_neg bound]
    exact sourceTautology_sat _

private def sourceStdPositive (s : State) (a d : Nat) : SourceSatClause :=
  if 0 < d ∧ a+14*d < board then
    (List.range 15).filterMap fun t =>
      let p := a+t*d
      if s.candidates.testBit (stride*p) = true then some (p,true) else none
  else sourceTautology

private theorem sourceStdPositive_sat {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (hb : NoBlueRuns c) (a d : Nat) :
    (sourceStdPositive s a d).eval c = true := by
  by_cases bound : 0 < d ∧ a+14*d < board
  · rw [sourceStdPositive, if_pos bound]
    obtain ⟨t, red⟩ := hb a d bound.1 bound.2
    have le : t.val*d ≤ 14*d := Nat.mul_le_mul_right _ (by omega)
    have available := hc.possible (a+t.val*d) ⟨by omega, red⟩
    apply sourceLiteral_sat ?_ red
    exact List.mem_filterMap.mpr ⟨t.val, List.mem_range.mpr t.isLt, by simp [available]⟩
  · rw [sourceStdPositive, if_neg bound]
    exact sourceTautology_sat _

private def sourceStdClause (s : State) (i : Nat) : SourceSatClause :=
  let a := i % board
  let group := i / board
  if group < 108 then sourceStdNegative s a (group+1)
  else if group < 123 then sourceStdPositive s a (group-107)
  else sourceTautology

private theorem sourceStdClause_sat {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (hr : NoRedTriples c) (hb : NoBlueRuns c) (i : Nat) :
    (sourceStdClause s i).eval c = true := by
  dsimp only [sourceStdClause]
  split
  · exact sourceStdNegative_sat hc hr _ _
  · split
    · exact sourceStdPositive_sat hc hb _ _
    · exact sourceTautology_sat _

private def sourceStdCnf (s : State) (origins : List Nat) : Std.Sat.CNF Nat :=
  ⟨(origins.map (sourceStdClause s)).toArray⟩

private theorem sourceStdCnf_sat {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (hr : NoRedTriples c) (hb : NoBlueRuns c) (origins : List Nat) :
    (sourceStdCnf s origins).eval c = true := by
  rw [sourceStdCnf, Std.Sat.CNF.eval, List.all_toArray, List.all_map]
  exact List.all_eq_true.mpr fun i _ => sourceStdClause_sat hc hr hb i

private theorem closedOfStdCnfUnsat (s : State) (origins : List Nat)
    (unsat : (sourceStdCnf s origins).Unsat) : Closed s := by
  intro c hr hb hc
  have sat := sourceStdCnf_sat hc hr hb origins
  rw [unsat c] at sat
  contradiction
