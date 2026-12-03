import Mathlib.Tactic

namespace Green17Bridge

/-- A literal is satisfied when its cell agrees with its Boolean polarity. -/
abbrev Literal (α : Type) := α × Bool
abbrev CNF.Clause (α : Type) := List (Literal α)

structure CNF (α : Type) where
  clauses : Array (CNF.Clause α)

namespace CNF

def Clause.eval (f : α → Bool) (c : Clause α) : Bool :=
  c.any fun l => f l.1 == l.2

@[simp] theorem Clause.eval_nil (f : α → Bool) : Clause.eval f [] = false := rfl

@[simp] theorem Clause.eval_cons (f : α → Bool) (l : Literal α) (c : Clause α) :
    Clause.eval f (l :: c) = (f l.1 == l.2 || Clause.eval f c) := rfl

def eval (f : α → Bool) (F : CNF α) : Bool := F.clauses.all fun c => c.eval f

def Unsat (F : CNF α) : Prop := ∀ f, F.eval f = false

end CNF


def apClause (m : Nat) (pol : Bool) (a d : Nat) : CNF.Clause Nat :=
  (List.range (m + 1)).map fun t => (a + t * d, pol)

def apClauses (m : Nat) (pol : Bool) : List (CNF.Clause Nat) :=
  (List.range (277 / m)).flatMap fun j =>
    (List.range (278 - m * (j + 1))).map fun a => apClause m pol a (j + 1)

def pairClause (d : Nat) : CNF.Clause Nat :=
  [(278 - 2 * d, false), (278 - d, false)]

def pairClauses : List (CNF.Clause Nat) :=
  (List.range 139).map fun j => pairClause (j + 1)

def witnessClause : CNF.Clause Nat :=
  (List.range 15).map fun j => (261 + j, true)

def counterexampleCNF : CNF Nat :=
  ⟨(apClauses 2 false ++ (apClauses 16 true ++ (pairClauses ++
    [[(277, false)], [(276, false)], witnessClause]))).toArray⟩

private theorem apClause_eval (f : Nat → Bool) (m : Nat) (pol : Bool) (a d : Nat)
    (h : ¬ ∀ t : Fin (m + 1), f (a + t.val * d) = !pol) :
    (apClause m pol a d).eval f = true := by
  obtain ⟨t, ht⟩ := Classical.not_forall.mp h
  have hpol : f (a + t.val * d) = pol := by
    cases hp : pol <;> cases hf : f (a + t.val * d) <;> simp_all
  apply List.any_eq_true.mpr
  exact ⟨(a + t.val * d, pol), List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩,
    by simp only [hpol, beq_self_eq_true]⟩

private theorem family_eval (f : Nat → Bool) (m : Nat) (pol : Bool)
    (h : ∀ a d : Nat, 0 < d → a + m * d < 278 →
      ¬ ∀ t : Fin (m + 1), f (a + t.val * d) = !pol)
    {c : CNF.Clause Nat} (hc : c ∈ apClauses m pol) : c.eval f = true := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
  have ha' := List.mem_range.mp ha
  exact apClause_eval f m pol a (j + 1) (h a (j + 1) (by omega) (by omega))

theorem h4_of_unsat (hu : counterexampleCNF.Unsat) :
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = false →
    (∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true := by
  intro r hred hblue _ _ h277 h276 hw
  by_contra hn
  let f (i : Nat) := r (Fin.ofNat 278 i)
  have hsat : counterexampleCNF.eval f = true := by
    rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with hr | hc
    · apply family_eval f 2 false _ hr
      intro a d hd he
      exact hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
    rcases List.mem_append.mp hc with hb | hc
    · apply family_eval f 16 true _ hb
      intro a d hd he
      exact hblue ⟨a, by omega⟩ ⟨d, by omega⟩ hd he
    rcases List.mem_append.mp hc with hp | hs
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj' := List.mem_range.mp hj
      let d := j + 1
      have hnos : ¬ (f (278 - 2 * d) = true ∧ f (278 - d) = true) := by
        rintro ⟨ha, hb⟩
        apply hn
        refine ⟨⟨d, by dsimp [d]; omega⟩, by dsimp [d]; omega, ?_⟩
        intro t
        fin_cases t
        · simpa [f] using ha
        · simpa [f] using hb
      change (pairClause d).eval f = true
      cases ha : f (278 - 2 * d) <;> cases hb : f (278 - d) <;>
        simp_all [pairClause]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · simp [f]
      exact h277
    · simp [f]
      exact h276
    · obtain ⟨k, hlo, hhi, hk⟩ := hw
      apply List.any_eq_true.mpr
      refine ⟨(k, true), List.mem_map.mpr ⟨k - 261, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · exact congrArg (fun x : Nat => (x, true)) (by omega : 261 + (k - 261) = k)
      · simp [f]
        exact hk
  have hf := hu f
  rw [hsat] at hf
  cases hf


namespace RUP

abbrev Clause := CNF.Clause Nat
abbrev DB := Array Clause
abbrev Step := Clause × List Nat

/-- Identifiers start at 1, as in DIMACS. Accumulated literals are known false. -/
def propagate (db : DB) (falsified : Clause) : List Nat → Bool
  | [] => false
  | 0 :: _ => false
  | (i + 1) :: hints =>
    match db[i]? with
    | none => false
    | some c =>
      match c.filter (fun l => !falsified.contains l) with
      | [] => true
      | [l] => propagate db ((l.1, !l.2) :: falsified) hints
      | _ => false

def replay (db : DB) : List Step → Bool
  | [] => false
  | (c, hints) :: steps =>
    propagate db c hints && (c.isEmpty || replay (db.push c) steps)

private def allSat (f : Nat → Bool) (db : DB) : Prop :=
  ∀ c ∈ db, c.eval f = true

private def allFalse (f : Nat → Bool) (ls : Clause) : Prop :=
  ∀ l ∈ ls, f l.1 ≠ l.2

private theorem opposition (v b : Bool) (h : v = b) : v ≠ !b := by
  subst v
  cases b <;> decide

private theorem propagate_false (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (args : Clause) (hargs : allFalse f args) (hs : List Nat)
    (hok : propagate db args hs = true) : False := by
  induction hs generalizing args with
  | nil => simp [propagate] at hok
  | cons id hs ih =>
    cases id with
    | zero => simp [propagate] at hok
    | succ i =>
      cases he : db[i]? with
      | none => simp [propagate, he] at hok
      | some c =>
        have hc : c ∈ db := Array.mem_of_getElem? he
        obtain ⟨l, hl, hval⟩ := List.any_eq_true.mp (hdb c hc)
        have hv : f l.1 = l.2 := beq_iff_eq.mp hval
        have ha : l ∉ args := fun h => hargs l h hv
        have hm : l ∈ c.filter (fun x => !args.contains x) :=
          List.mem_filter.mpr ⟨hl, by simpa using ha⟩
        cases hrem : c.filter (fun x => !args.contains x) with
        | nil => rw [hrem] at hm
                 cases hm
        | cons x xs =>
          cases xs with
          | nil =>
            have heq : l = x := by rw [hrem] at hm; simpa using hm
            subst x
            apply ih ((l.1, !l.2) :: args) _ (by simpa only [propagate, he, hrem] using hok)
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact opposition _ _ hv
            · exact hargs y hy
          | cons x xs => simp only [propagate, he, hrem, Bool.false_eq_true] at hok

private theorem justified (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (c : Clause) (hs : List Nat) (hok : propagate db c hs = true) : c.eval f = true := by
  apply List.any_eq_true.mpr
  by_contra hn
  apply propagate_false f db hdb c _ hs hok
  intro l hl he
  exact hn ⟨l, hl, by simp [he]⟩

theorem clause_sound (F : CNF Nat) (c : Clause) (hints : List Nat)
    (h : propagate F.clauses c hints = true) (f : Nat → Bool) (hsat : F.eval f = true) :
    c.eval f = true :=
  justified f F.clauses (Array.all_eq_true_iff_forall_mem.mp hsat) c hints h

private theorem replay_false (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (steps : List Step) (hok : replay db steps = true) : False := by
  induction steps generalizing db with
  | nil => simp [replay] at hok
  | cons step steps ih =>
    obtain ⟨c, hints⟩ := step
    have ⟨hp, hnext⟩ := Bool.and_eq_true_iff.mp hok
    have hc := justified f db hdb c hints hp
    cases c with
    | nil => simp at hc
    | cons l c =>
      apply ih (db.push (l :: c)) _ (by simpa using hnext)
      intro x hx
      rcases Array.mem_push.mp hx with h | rfl
      · exact hdb x h
      · exact hc

theorem sound (F : CNF Nat) (steps : List Step) (h : replay F.clauses steps = true) :
    F.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro he
  exact replay_false f F.clauses (Array.all_eq_true_iff_forall_mem.mp he) steps h

end RUP

end Green17Bridge

namespace Green17Bridge
private def sourceH4 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = false →
    (∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

example (h : counterexampleCNF.Unsat) : sourceH4 := h4_of_unsat h
end Green17Bridge

namespace Green17Bridge

private def square : CNF Nat :=
  ⟨#[[(0,true),(1,true)], [(0,false),(1,true)],
     [(0,true),(1,false)], [(0,false),(1,false)]]⟩

private def squareProof : List RUP.Step :=
  [([(1,true)], [1,2]), ([(1,false)], [3,4]), ([], [5,6])]

theorem square_unsat : square.Unsat :=
  RUP.sound square squareProof (by decide +kernel)

example : RUP.replay square.clauses (squareProof.take 2) = false := by decide +kernel
example : RUP.replay square.clauses [([], [0])] = false := by decide +kernel
example : RUP.replay square.clauses [([], [9])] = false := by decide +kernel
example : RUP.replay square.clauses [([], [1,2,3,4])] = false := by decide +kernel

#print axioms square_unsat
#print axioms h4_of_unsat
#print axioms RUP.sound

private def dimacsRow (c : CNF.Clause Nat) : String :=
  String.join (c.map fun (i, b) => (if b then "" else "-") ++ toString (i+1) ++ " ") ++ "0\n"

#eval do
  let cs := counterexampleCNF.clauses
  let head := "p cnf 278 " ++ toString cs.size ++ "\n"
  let rows := String.join (cs.toList.map dimacsRow)
  IO.FS.writeFile "/workspace/scratch/05e0b90a0d8e/resume/green/formal/tmp/lean-h4.cnf" (head ++ rows)

end Green17Bridge

namespace Green17Bridge
private def inputsForFirstLearned : CNF Nat := ⟨#[[(134,false),(206,false)],
[(138,false),(206,false),(274,false)],
[(141,false),(206,false),(271,false)],
[(150,false),(206,false),(262,false)],
[(169,false),(206,false),(243,false)],
[(203,false),(216,false),(229,false)],
[(187,false),(229,false),(271,false)],
[(207,false),(229,false),(251,false)],
[(154,false),(216,false)],
[(158,false),(216,false),(274,false)],
[(216,false),(239,false),(262,false)],
[(216,false),(232,false),(248,false)],
[(215,false),(243,false),(271,false)],
[(235,false),(243,false),(251,false)],
[(218,false),(248,false)],
[(225,false),(248,false),(271,false)],
[(231,false),(251,false),(271,false)],
[(246,false),(262,false)],
[(253,false),(262,false),(271,false)],
[(204,false),(205,false),(206,false)],
[(162,false),(205,false),(248,false)],
[(159,false),(205,false),(251,false)],
[(145,false),(205,false),(265,false)],
[(139,false),(205,false),(271,false)],
[(136,false),(205,false),(274,false)],
[(143,true),(144,true),(145,true),(146,true),(147,true),(148,true),(149,true),(150,true),(151,true),(152,true),(153,true),(154,true),(155,true),(156,true),(157,true),(158,true),(159,true)],
[(134,true),(135,true),(136,true),(137,true),(138,true),(139,true),(140,true),(141,true),(142,true),(143,true),(144,true),(145,true),(146,true),(147,true),(148,true),(149,true),(150,true)],
[(151,false),(190,false),(229,false)],
[(151,false),(197,false),(243,false)],
[(142,false),(179,false),(216,false)],
[(142,false),(195,false),(248,false)],
[(155,true),(162,true),(169,true),(176,true),(183,true),(190,true),(197,true),(204,true),(211,true),(218,true),(225,true),(232,true),(239,true),(246,true),(253,true),(260,true),(267,true)],
[(175,true),(179,true),(183,true),(187,true),(191,true),(195,true),(199,true),(203,true),(207,true),(211,true),(215,true),(219,true),(223,true),(227,true),(231,true),(235,true),(239,true)],
[(176,false),(191,false),(206,false)]]⟩
private def firstLearned : CNF.Clause Nat := [(205,false),(135,true),(148,true),(155,true),(199,true),(137,true),(146,true),(206,false),(140,true),(143,true),(144,true),(147,true),(149,true),(152,true),(153,true),(156,true),(175,true),(183,true),(229,false),(157,true),(216,false),(219,true),(223,true),(211,true),(243,false),(248,false),(227,true),(251,false),(262,false),(265,false),(260,true),(267,true),(271,false),(274,false)]
theorem firstLearnedConditional (f : Nat → Bool) (h : inputsForFirstLearned.eval f = true) :
    firstLearned.eval f = true :=
  RUP.clause_sound inputsForFirstLearned firstLearned ((List.range 34).map (· + 1))
    (by decide +kernel) f h
#print axioms firstLearnedConditional
end Green17Bridge
