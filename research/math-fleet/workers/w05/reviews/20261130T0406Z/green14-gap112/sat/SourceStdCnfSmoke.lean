import Lean
import Mathlib.Tactic.DefEqTransformations

namespace OMA.W315Gap112

private def board : Nat := 218

private def stride : Nat := 9

private structure State where
  candidates : Nat
  marked : Nat
  reflected : Nat
  doubled : Nat
  evenHalf : Nat
  oddHalf : Nat
  deriving DecidableEq

private def HasRed (c : Nat → Bool) (p : Nat) : Prop := p < board ∧ c p = true

private def NoRedTriples (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a + 2*d < board →
    ¬(c a = true ∧ c (a+d) = true ∧ c (a+2*d) = true)

private def NoBlueRuns (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a+14*d < board → ∃ t : Fin 15, c (a+t.val*d) = true

private structure Compatible (s : State) (c : Nat → Bool) : Prop where
  possible : ∀ p, HasRed c p → s.candidates.testBit (stride*p) = true
  reflect : ∀ i, s.reflected.testBit i = true →
    ∃ p, HasRed c p ∧ i = stride*(board-1-p)
  double : ∀ i, s.doubled.testBit i = true → ∃ p, HasRed c p ∧ i = stride*(2*p)
  even : ∀ i, s.evenHalf.testBit i = true → ∃ p, HasRed c p ∧ p%2=0 ∧ i = stride*(p/2)
  odd : ∀ i, s.oddHalf.testBit i = true → ∃ p, HasRed c p ∧ p%2=1 ∧ i = stride*(p/2)

private def Closed (s : State) : Prop :=
  ∀ c, NoRedTriples c → NoBlueRuns c → Compatible s c → False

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

private def cnfSmokeState : State := ⟨262657, 0, 0, 68719476737, 0, 0⟩

private def cnfSmokeOrigin (i : Nat) : Nat := if i = 0 then 0 else 23981

private theorem cnfSmoke (r : Nat → Prop) (h : (sourceTree cnfSmokeState cnfSmokeOrigin 1 0).holds r) :
    False := by
  reduce at h
  exact h.1 h.2

private theorem cnfSmokeClosed : Closed cnfSmokeState :=
  closedOfSourceUnsat cnfSmokeState cnfSmokeOrigin 1 cnfSmoke

#print axioms sourceAtom_iff
#print axioms sourceTree_sound
#print axioms closedOfSourceUnsat
#print axioms cnfSmoke
#print axioms cnfSmokeClosed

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

private theorem typedSmokeRows : (sourceStdCnf cnfSmokeState [0, 23981]).clauses =
    #[[(1,false)],[(1,true)]] := by decide +kernel

private theorem typedSmokeUnsat : (sourceStdCnf cnfSmokeState [0, 23981]).Unsat := by
  intro c
  unfold Std.Sat.CNF.eval
  rw [typedSmokeRows]
  cases h : c 1 <;> simp [Std.Sat.CNF.Clause.eval, h]

private theorem typedSmokeClosed : Closed cnfSmokeState :=
  closedOfStdCnfUnsat cnfSmokeState [0,23981] typedSmokeUnsat

#print axioms sourceStdCnf_sat
#print axioms closedOfStdCnfUnsat
#print axioms typedSmokeRows
#print axioms typedSmokeUnsat
#print axioms typedSmokeClosed

end OMA.W315Gap112
