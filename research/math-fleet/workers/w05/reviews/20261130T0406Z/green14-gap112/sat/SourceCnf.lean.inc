private inductive SourceForm
  | yes
  | no
  | atom (p : Nat)
  | both (a b : SourceForm)
  | either (a b : SourceForm)
  | neg (a : SourceForm)

private def SourceForm.holds (r : Nat → Prop) : SourceForm → Prop
  | .yes => True
  | .no => False
  | .atom p => r p
  | .both a b => a.holds r ∧ b.holds r
  | .either a b => a.holds r ∨ b.holds r
  | .neg a => ¬ a.holds r

private def sourceAnd : SourceForm → SourceForm → SourceForm
  | .no, _ | _, .no => .no
  | .yes, b => b
  | a, .yes => a
  | a, b => .both a b

private def sourceOr : SourceForm → SourceForm → SourceForm
  | .yes, _ | _, .yes => .yes
  | .no, b => b
  | a, .no => a
  | a, b => .either a b

private def sourceNot : SourceForm → SourceForm
  | .yes => .no
  | .no => .yes
  | a => .neg a

private theorem sourceAnd_iff (r : Nat → Prop) (a b : SourceForm) :
    (sourceAnd a b).holds r ↔ a.holds r ∧ b.holds r := by
  cases a <;> cases b <;> simp [sourceAnd, SourceForm.holds]

private theorem sourceOr_iff (r : Nat → Prop) (a b : SourceForm) :
    (sourceOr a b).holds r ↔ a.holds r ∨ b.holds r := by
  cases a <;> cases b <;> simp [sourceOr, SourceForm.holds]

private theorem sourceNot_iff (r : Nat → Prop) (a : SourceForm) :
    (sourceNot a).holds r ↔ ¬ a.holds r := by
  cases a <;> simp [sourceNot, SourceForm.holds]

private def sourceAtom (s : State) (p : Nat) : SourceForm :=
  if s.doubled.testBit (stride*(2*p)) = true then .yes
  else if s.candidates.testBit (stride*p) = true then .atom p else .no

private theorem sourceAtom_iff {s : State} {c : Nat → Bool}
    (hc : Compatible s c) {p : Nat} (hp : p < board) :
    (sourceAtom s p).holds (fun q => c q = true) ↔ c p = true := by
  by_cases red : s.doubled.testBit (stride*(2*p)) = true
  · obtain ⟨q, hq, he⟩ := hc.double _ red
    have e : p = q := by
      dsimp [stride] at he
      omega
    subst q
    rw [sourceAtom, if_pos red]
    exact ⟨fun _ => hq.2, fun _ => True.intro⟩
  · rw [sourceAtom, if_neg red]
    by_cases possible : s.candidates.testBit (stride*p) = true
    · rw [if_pos possible]
      exact Iff.rfl
    · rw [if_neg possible]
      exact ⟨False.elim, fun eq => possible (hc.possible p ⟨hp, eq⟩)⟩

private def sourceRow (s : State) (d : Nat) : Nat → Nat → SourceForm
  | 0, _ => .no
  | n+1, a => sourceOr (sourceAtom s a) (sourceRow s d n (a+d))

private theorem sourceRow_of_red {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (d n a t : Nat) (ht : t < n)
    (hp : a+t*d < board) (hr : c (a+t*d) = true) :
    (sourceRow s d n a).holds (fun q => c q = true) := by
  induction n generalizing a t with
  | zero => omega
  | succ n ih =>
    rw [sourceRow, sourceOr_iff]
    cases t with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero] at hp hr
      exact Or.inl ((sourceAtom_iff hc hp).mpr hr)
    | succ t =>
      have e : (a+d)+t*d = a+(t+1)*d := by rw [Nat.succ_mul]; omega
      exact Or.inr (ih (a+d) t (by omega) (e.symm ▸ hp) (e.symm ▸ hr))

private def sourceNegative (s : State) (a d : Nat) : SourceForm :=
  if 0 < d ∧ a+2*d < board then
    sourceNot (sourceAnd (sourceAtom s a)
      (sourceAnd (sourceAtom s (a+d)) (sourceAtom s (a+2*d))))
  else .yes

private theorem sourceNegative_sound {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (h : NoRedTriples c) (a d : Nat) :
    (sourceNegative s a d).holds (fun p => c p = true) := by
  by_cases bound : 0 < d ∧ a+2*d < board
  · rw [sourceNegative, if_pos bound, sourceNot_iff, sourceAnd_iff, sourceAnd_iff]
    intro ⟨h₀, h₁, h₂⟩
    exact h a d bound.1 bound.2 ⟨(sourceAtom_iff hc (by omega : a < board)).mp h₀,
      (sourceAtom_iff hc (by omega : a+d < board)).mp h₁,
      (sourceAtom_iff hc bound.2).mp h₂⟩
  · rw [sourceNegative, if_neg bound]
    exact True.intro

private def sourcePositive (s : State) (a d : Nat) : SourceForm :=
  if 0 < d ∧ a+14*d < board then sourceRow s d 15 a else .yes

private theorem sourcePositive_sound {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (h : NoBlueRuns c) (a d : Nat) :
    (sourcePositive s a d).holds (fun p => c p = true) := by
  by_cases bound : 0 < d ∧ a+14*d < board
  · rw [sourcePositive, if_pos bound]
    obtain ⟨t, ht⟩ := h a d bound.1 bound.2
    have le : t.val*d ≤ 14*d := Nat.mul_le_mul_right _ (by omega)
    exact sourceRow_of_red hc d 15 a t.val t.isLt (by omega) ht
  · rw [sourcePositive, if_neg bound]
    exact True.intro

private def sourceClause (s : State) (i : Nat) : SourceForm :=
  let a := i % board
  let group := i / board
  if group < 108 then sourceNegative s a (group+1)
  else if group < 123 then sourcePositive s a (group-107)
  else .yes

private theorem sourceClause_sound {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (hr : NoRedTriples c) (hb : NoBlueRuns c) (i : Nat) :
    (sourceClause s i).holds (fun p => c p = true) := by
  dsimp only [sourceClause]
  split
  · exact sourceNegative_sound hc hr _ _
  · split
    · exact sourcePositive_sound hc hb _ _
    · exact True.intro

private def sourceTree (s : State) (origin : Nat → Nat) : Nat → Nat → SourceForm
  | 0, i => sourceClause s (origin i)
  | n+1, i => sourceAnd (sourceTree s origin n (2*i)) (sourceTree s origin n (2*i+1))

private theorem sourceTree_sound {s : State} {c : Nat → Bool}
    (hc : Compatible s c) (hr : NoRedTriples c) (hb : NoBlueRuns c)
    (origin : Nat → Nat) (n i : Nat) :
    (sourceTree s origin n i).holds (fun p => c p = true) := by
  induction n generalizing i with
  | zero => exact sourceClause_sound hc hr hb _
  | succ n ih =>
    rw [sourceTree, sourceAnd_iff]
    exact ⟨ih _, ih _⟩

private theorem closedOfSourceUnsat (s : State) (origin : Nat → Nat) (depth : Nat)
    (unsat : ∀ r : Nat → Prop, (sourceTree s origin depth 0).holds r → False) : Closed s := by
  intro c hr hb hc
  exact unsat (fun p => c p = true) (sourceTree_sound hc hr hb origin depth 0)
