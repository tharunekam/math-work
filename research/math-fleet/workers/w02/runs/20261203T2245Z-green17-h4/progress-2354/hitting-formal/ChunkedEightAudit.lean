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


namespace GreenHitting

def NoTriple (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → f a = true → f (a+d) = true → f (a+2*d) = true → False

def Off (f : Nat → Bool) (b : Nat) : Prop := ∀ i, b.testBit i = true → f i = false

private theorem off_zero (f : Nat → Bool) : Off f 0 := by simp [Off]

private theorem off_bit {f : Nat → Bool} {i : Nat} (h : f i = false) : Off f (2^i) := by
  intro j h'
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h'
  simpa [← h'] using h

private theorem off_or {f : Nat → Bool} {a b : Nat} (h : Off f a) (k : Off f b) :
    Off f (a ||| b) := by
  intro i t
  rw [Nat.testBit_or, Bool.or_eq_true] at t
  exact t.elim (h i) (k i)

def ordered (a b : Nat) : Nat :=
  let d := b-a
  (if d ≤ a then 2^(a-d) else 0) ||| (2^(b+d)) |||
    (if d%2 = 0 then 2^(a+d/2) else 0)

private theorem ordered_safe {f : Nat → Bool} (h : NoTriple f) {a b : Nat} (hlt : a < b)
    (ha : f a = true) (hb : f b = true) : Off f (ordered a b) := by
  unfold ordered
  apply off_or
  · apply off_or
    · split
      · apply off_bit
        apply Bool.eq_false_iff.mpr
        intro hc
        apply h (a-(b-a)) (b-a) (by omega) hc
        · simpa only [show a-(b-a)+(b-a)=a by omega] using ha
        · simpa only [show a-(b-a)+2*(b-a)=b by omega] using hb
      · exact off_zero _
    · apply off_bit
      apply Bool.eq_false_iff.mpr
      intro hc
      apply h a (b-a) (by omega) ha
      · simpa only [show a+(b-a)=b by omega] using hb
      · simpa only [show a+2*(b-a)=b+(b-a) by omega] using hc
  · split
    · apply off_bit
      apply Bool.eq_false_iff.mpr
      intro hc
      apply h a ((b-a)/2) (by omega) ha hc
      simpa only [show a+2*((b-a)/2)=b by omega] using hb
    · exact off_zero _

def completions (a b : Nat) : Nat :=
  if a<b then ordered a b else if b<a then ordered b a else 0

private theorem completions_safe {f : Nat → Bool} (h : NoTriple f) {a b : Nat}
    (ha : f a = true) (hb : f b = true) : Off f (completions a b) := by
  unfold completions
  split
  · exact ordered_safe h ‹a<b› ha hb
  · split
    · exact ordered_safe h ‹b<a› hb ha
    · exact off_zero _

structure State where
  red : List Nat
  blue : Nat

def State.OK (s : State) (f : Nat → Bool) := (∀ x ∈ s.red, f x = true) ∧ Off f s.blue

def red (s : State) (x : Nat) : State :=
  ⟨x :: s.red, s.red.foldl (fun m y => m ||| completions x y) s.blue⟩

def blue (s : State) (x : Nat) : State := {s with blue := s.blue ||| 2^x}

private theorem red_ok {f : Nat → Bool} (h : NoTriple f) {s : State} (hs : s.OK f)
    {x : Nat} (hx : f x = true) : (red s x).OK f := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hs.1 y hy
  · have aux (rs : List Nat) (m : Nat) (hr : ∀ y ∈ rs, f y = true) (hm : Off f m) :
        Off f (rs.foldl (fun a y => a ||| completions x y) m) := by
      induction rs generalizing m with
      | nil => exact hm
      | cons y rs ih =>
        exact ih _ (fun z hz => hr z (by simp [hz]))
          (off_or hm (completions_safe h hx (hr y (by simp))))
    exact aux s.red s.blue hs.1 hs.2

private theorem blue_ok {f : Nat → Bool} {s : State} (hs : s.OK f)
    {x : Nat} (hx : f x = false) : (blue s x).OK f := ⟨hs.1, off_or hs.2 (off_bit hx)⟩

def ap (a d len : Nat) := (List.range len).map fun j => a+j*d

def edge (w : Nat) : Option (List Nat) :=
  if w = 8191 then some (ap 261 1 15) else
    let a := w % 278
    let d := w / 278 + 1
    if a+16*d < 278 then some (ap a d 17) else none

structure HasEdges (f : Nat → Bool) : Prop where
  long : ∀ a d, 0 < d → a+16*d < 278 → ∃ x ∈ ap a d 17, f x = true
  tail : ∃ x ∈ ap 261 1 15, f x = true

private theorem edge_positive {f : Nat → Bool} (h : HasEdges f) {w : Nat} {xs : List Nat}
    (he : edge w = some xs) : ∃ x ∈ xs, f x = true := by
  unfold edge at he
  split at he
  · cases he
    exact h.tail
  · dsimp only at he
    split at he
    · cases he
      exact h.long _ _ (by omega) (by assumption)
    · contradiction

/-- A chunk contains base-8192 words in least-significant-first order, with a leading sentinel 1. -/
def read : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: xs =>
    if x < 8192 then none else
      let rest := x / 8192
      some (x % 8192, if rest = 1 then xs else rest :: xs)

def branches (child : State → List Nat → Option (List Nat)) (xs : List Nat) (s : State)
    (data : List Nat) : Option (List Nat) :=
  match xs with
  | [] => some data
  | x :: tail =>
    if s.blue.testBit x then branches child tail s data else
      match child (red s x) data with
      | none => none
      | some next => branches child tail (blue s x) next

def visit : Nat → State → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, s, data => do
    let (w, tail) ← read data
    let candidates ← edge w
    branches (visit fuel) candidates s tail

private theorem branches_sound {f : Nat → Bool} (hn : NoTriple f)
    {child : State → List Nat → Option (List Nat)}
    (hchild : ∀ s i j, s.OK f → child s i = some j → False)
    (xs : List Nat) (s : State) (i j : List Nat) (hs : s.OK f)
    (hv : branches child xs s i = some j) : ∀ x ∈ xs, f x = false := by
  induction xs generalizing s i with
  | nil => simp
  | cons x xs ih =>
    unfold branches at hv
    split at hv
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hs.2 _ (by assumption)
      · exact ih s i hs hv y hy
    · split at hv
      · contradiction
      · rename_i next hnext
        have hx : f x = false := by
          apply Bool.eq_false_iff.mpr
          intro hr
          exact hchild _ _ _ (red_ok hn hs hr) hnext
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ih _ next (blue_ok hs hx) hv y hy

theorem visit_sound {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) (fuel : Nat)
    (s : State) (i j : List Nat) (hs : s.OK f) (hv : visit fuel s i = some j) : False := by
  induction fuel generalizing s i j with
  | zero => simp [visit] at hv
  | succ fuel ih =>
    cases hr : read i with
    | none => simp [visit, hr] at hv
    | some p =>
      rcases p with ⟨w, tail⟩
      cases he : edge w with
      | none => simp [visit, hr, he] at hv
      | some xs =>
        have hb : branches (visit fuel) xs s tail = some j := by simpa [visit, hr, he] using hv
        obtain ⟨x, hx, hxred⟩ := edge_positive hp he
        exact Bool.noConfusion ((branches_sound hn ih xs s tail j hs hb x hx).symm.trans hxred)

def initial : State := ⟨[278], 2^276 ||| 2^277⟩

def assumeRed (xs : List Nat) := xs.foldl red initial

theorem initial_ok {f : Nat → Bool} (hr : f 278 = true) (h₁ : f 276 = false)
    (h₂ : f 277 = false) : initial.OK f := by
  refine ⟨?_, off_or (off_bit h₁) (off_bit h₂)⟩
  intro x hx
  have e : x = 278 := List.mem_singleton.mp hx
  exact e.symm ▸ hr

theorem assume_ok {f : Nat → Bool} (hn : NoTriple f) (hi : initial.OK f) (xs : List Nat)
    (h : ∀ x ∈ xs, f x = true) : (assumeRed xs).OK f := by
  have aux (s : State) (hs : s.OK f) (ys : List Nat) (hh : ∀ x ∈ ys, f x = true) :
      (ys.foldl red s).OK f := by
    induction ys generalizing s with
    | nil => exact hs
    | cons y ys ih =>
      exact ih _ (red_ok hn hs (hh _ (by simp))) (fun z hz => hh _ (by simp [hz]))
  exact aux _ hi xs h

end GreenHitting

namespace GreenHitting

def same (u v : State) : Bool := u.blue == v.blue && u.red == v.red

theorem same_eq {a b : State} (h : same a b = true) : a = b := by
  cases a; cases b
  simp_all [same]

def cutVisit (cuts : List State) : Nat → State → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, s, data => do
    let (w, tail) ← read data
    if 5000 ≤ w ∧ w < 8191 then
      let t ← cuts[w-5000]?
      if same t s then some tail else none
    else
      let xs ← edge w
      branches (cutVisit cuts fuel) xs s tail

def AllBad (f : Nat → Bool) : List State → Prop
  | [] => True
  | s :: tail => (¬s.OK f) ∧ AllBad f tail

private theorem bad_mem {f : Nat → Bool} {cuts : List State} (h : AllBad f cuts) {t : State}
    (hm : t ∈ cuts) : ¬t.OK f := by
  induction cuts with
  | nil => simp at hm
  | cons u us ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih h.2 hm

theorem refuteChunk (s : State) (cuts : List State) (data : List Nat)
    (hcheck : cutVisit cuts 20 s data = some [])
    {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) (hc : AllBad f cuts) : ¬s.OK f := by
  have aux (fuel : Nat) (s : State) (i j : List Nat) (hs : s.OK f)
      (h : cutVisit cuts fuel s i = some j) : False := by
    induction fuel generalizing s i j with
    | zero => simp [cutVisit] at h
    | succ fuel ih =>
      cases hr : read i with
      | none => simp [cutVisit,hr] at h
      | some p =>
        rcases p with ⟨w,tail⟩
        by_cases hh : 5000≤w ∧ w<8191
        · cases hg : cuts[w-5000]? with
          | none => simp [cutVisit,hr,hh,hg] at h
          | some t =>
            by_cases he : same t s = true
            · exact bad_mem hc (List.mem_of_getElem? hg) ((same_eq he).symm ▸ hs)
            · simp [cutVisit,hr,hh,hg,he] at h
        · cases he : edge w with
          | none => simp [cutVisit,hr,hh,he] at h
          | some xs =>
            have hb : branches (cutVisit cuts fuel) xs s tail = some j := by
              simpa [cutVisit,hr,hh,he] using h
            obtain ⟨x,hx,hxr⟩ := edge_positive hp he
            exact Bool.noConfusion ((branches_sound hn ih xs s tail j hs hb x hx).symm.trans hxr)
  exact fun hs => aux 20 s data [] hs hcheck

end GreenHitting

namespace GreenHitting
open Green17Bridge

def extend (f : Nat → Bool) (i : Nat) : Bool :=
  if i < 278 then f i else decide (i = 278)

private theorem ap_mem {m a d : Nat} (pol : Bool) (hd : 0 < d) (hd' : d ≤ 277/m)
    (he : a+m*d<278) : apClause m pol a d ∈ apClauses m pol := by
  apply List.mem_flatMap.mpr
  refine ⟨d-1, List.mem_range.mpr (by omega), ?_⟩
  have hd1 : d-1+1=d := by omega
  apply List.mem_map.mpr
  exact ⟨a, List.mem_range.mpr (by rw [hd1]; omega), by rw [hd1]⟩

private theorem parts (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    (∀ c ∈ apClauses 2 false, Green17Bridge.CNF.Clause.eval f c = true) ∧
    (∀ c ∈ apClauses 16 true, Green17Bridge.CNF.Clause.eval f c = true) ∧
    (∀ c ∈ pairClauses, Green17Bridge.CNF.Clause.eval f c = true) ∧
    f 277 = false ∧ f 276 = false ∧ witnessClause.eval f = true := by
  simp only [Green17Bridge.CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true,
    List.mem_append, or_imp, forall_and, List.mem_cons, List.not_mem_nil, or_false] at hf
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, ?_, ?_⟩
  · simpa using hf.2.2.2.1 _ rfl
  · simpa using hf.2.2.2.2.1 _ rfl
  · exact hf.2.2.2.2.2 _ rfl

theorem noTriple_of_cnf {f : Nat → Bool} (hf : counterexampleCNF.eval f = true) :
    NoTriple (extend f) := by
  obtain ⟨hr, _, hp, _, _, _⟩ := parts f hf
  intro a d hd ha hb hc
  have he : a+2*d ≤ 278 := by
    by_contra! h
    simp [extend, show ¬a+2*d<278 by omega, show a+2*d≠278 by omega] at hc
  have hfa : f a = true := by simpa [extend,show a<278 by omega] using ha
  have hfb : f (a+d) = true := by simpa [extend,show a+d<278 by omega] using hb
  by_cases hl : a+2*d<278
  · have hfc : f (a+2*d) = true := by simpa [extend,hl] using hc
    have hcl := hr _ (ap_mem false hd (by omega : d≤277/2) hl)
    change ((f (a+0*d) == false) || ((f (a+1*d) == false) ||
      ((f (a+2*d) == false) || false))) = true at hcl
    simp [hfa,hfb,hfc] at hcl
  · have hpm : pairClause d ∈ pairClauses := by
      refine List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),?_⟩
      rw [show d-1+1=d by omega]
    have hcl := hp _ hpm
    simp [pairClause,show 278-2*d=a by omega,show 278-d=a+d by omega,hfa,hfb] at hcl

theorem edges_of_cnf {f : Nat → Bool} (hf : counterexampleCNF.eval f = true) :
    HasEdges (extend f) := by
  obtain ⟨_, hlong, _, _, _, htail⟩ := parts f hf
  constructor
  · intro a d hd he
    have hcl := hlong _ (ap_mem true hd (by omega : d≤277/16) he)
    obtain ⟨l, hl, hval⟩ := List.any_eq_true.mp hcl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have hj' := List.mem_range.mp hj
    have hmul : j*d ≤ 16*d := Nat.mul_le_mul_right d (by omega)
    refine ⟨a+j*d,List.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
    simpa [extend,show a+j*d<278 by omega] using hval
  · obtain ⟨l, hl, hval⟩ := List.any_eq_true.mp htail
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have hj' := List.mem_range.mp hj
    refine ⟨261+j,List.mem_map.mpr ⟨j,hj,by simp⟩,?_⟩
    simpa [extend,show 261+j<278 by omega] using hval

theorem initial_of_cnf {f : Nat → Bool} (hf : counterexampleCNF.eval f = true) :
    initial.OK (extend f) := by
  obtain ⟨_, _, _, h277, h276, _⟩ := parts f hf
  apply initial_ok
  · simp [extend]
  · simpa [extend] using h276
  · simpa [extend] using h277

theorem red_set_excluded (fuel : Nat) (seeds data : List Nat)
    (hbound : ∀ x ∈ seeds, x < 278)
    (checked : visit fuel (assumeRed seeds) data = some [])
    (f : Nat → Bool) (hformula : counterexampleCNF.eval f = true) :
    ¬ ∀ x ∈ seeds, f x = true := by
  intro h
  have he : ∀ x ∈ seeds, extend f x = true := fun x hx => by
    simpa [extend,hbound x hx] using h x hx
  have no3 := noTriple_of_cnf hformula
  exact visit_sound no3 (edges_of_cnf hformula) fuel _ _ _
    (assume_ok no3 (initial_of_cnf hformula) seeds he) checked

end GreenHitting

namespace GreenHitting
def s0 : State := ⟨[75,207,95,230,169,204,203,190,165,229,248,261,278],0x200002000800008200002008a80006823200838c0ca9600ba20345c83ea3aad950fbc66a0175f21c743fa39ddcd883070042420205090000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p0 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s0.OK f) :=
  refuteChunk s0 [] [0x103eb46815619905501f410c0ad0560b041582c105606540fa0aa1d88b04332d4705686651f88e369d02b0dd22b80d91b8811607e26b24305464f905502289ac07d0430f0815ab35160a4000f43ad59a8b051c60d027c82a8fc41660b112ac7840ad1da9ba4570077,0x11dd02ac7622c140513bc1a43ba03f0e6898e29f1db0b045702be1e10af85580d203e86501a48042778a781a42c12778b0432a6e214c2800d9807d04982441264cd25c05fc31ab2a05693483320ab1e1024c7844a003f02b41263c2048129015607e0cc82ac126b40,0x11608a811dc0931d6a490126d201d2866499c3ae4801f685fc39a4923d0874c2b80cca4901262c10c10ae02ec2c105682ac5460ab05520285700ab1dd200831c1951dd02b542e3b12840ed50044f90690ee832a3ad03f02b41261821d68ea432a6db1d882b4364195,0x12e985e942e8e327782a87740d24060ed476a0931dd0a60dc44ac40202a858207217f13e415a4be4f3974c3320ac3ed17503323ba0550ed4332d472e416d05200ad04993481543ba05606181269092690ef05700931da82b41584ef1d302a875a1a8056066415839a,0x140613307782b816093e482a4f905682a8dd00d220a8e89a5a2c1] (by decide +kernel) hn hp trivial
def s1 : State := ⟨[246,222,220,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002208800006823220158c8c2d450bb20bddcc3c6bfff972fffe4f515df20c740fa10d5c0d07070141420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p1 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s1.OK f) :=
  refuteChunk s1 [] [0x140e17501221b01db23e9a8cb0536a1f38e082c16a32471202a311db02ac1546e9049823d2240aa4800ae12243c205686a987e3b03820210dd23a90c6b09ce083a826728c4e087041e11c107822b83748eb47601b226b85910281824f80b0415a6fd40517709f2411,0x11dc8a892121aa2e51348dbc2b8055a46c77cc410499bb1a8c0933710ec4d68c310ca86360a2d3e04593482f080236f0f0815a6e90391281a724ce3e40a7c51ad2c25fbd087725d60459728d6a4ba1dca4905702b248524483146f34921f690142c169392fcbb84f9,0x12e50ee4bac8140458f083541956a31339654d356a3065412609140a20081229002471bd89f22b869a82280fcd4627ca045476d391db23e9a8c6f6160931da8c3b605582a80e206b266a4260964a603f0a35a383b936f1b785700ad6948ee4126d4659527e878407e,0x8f0815a3c20569ba41260aa374824c7840ad15c24902c88141608f085820ad37406081585dc27ca071028d460cab4e43226c348520445648142eb1729a8c3be48e2429a6a6e914f9339a8c3b915c06201145ca6a30ee4570d461d41bd90120934051b0d0284f9] (by decide +kernel) hn hp trivial
def s2 : State := ⟨[242,222,220,95,230,169,204,203,190,165,229,248,261,278],0x200000000800000200a800006823220158c0ce9450fa23bcddd3c63bff97afffe4f115df20d740fa14d5c0d07071050420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p2 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s2.OK f) :=
  refuteChunk s2 [] [0x13820b0566a0ab05524550085ee69f24701144ce1d806c07607040bd4178dec4ce2670ec03603a869c824d4747040c113e500291c37eb51875c0ab05505b899c4b4255c1787722b80568e7015408a6a30e585641aa049a4707840ac035024d0145dc25f93e4822a14,0x16a30f087440930568ae015a6e20bd05ba09c0aa1c91b8983cd3e045247187e5dc1609310a104f9160a4705645dc25f824cd862b8055024c7704b868713383602b8055024c0e905e48e23a8114d462778ab1022915408b518126a3b0c10af81222b26968a784fc3c9,0x11e105e8b540930bd0228b90182277a871008a126a32898bdc8090c52470bac2b815938e4fb407d595351899c6e90c102a8dacd2d582a045a1c07e27c93388220ad404afe03040aa4021f68f746c68270e69a7c90140517709f28fa15902b47701b215c02b42f40aa,0x4fd85d03e70e31a8c5ee59316d89de704] (by decide +kernel) hn hp trivial
def s3 : State := ⟨[246,220,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002208800006823020118c8c2d440bb203ddcc3c6bbff964fffe4a5155f208740fa10d5c0c07070141420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p3 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s3.OK f) :=
  refuteChunk s3 [] [0x148e0ee97e491c40220b097ad1f6a323e858291c4008f0498ed461dd02ac1543c22e50ae056491c047aca8dc4d462670ee93d83c2048a39832a6d43d9a398dc504e1d889e811e39240a1758b94b2a4659b507622b81591bb10286ec59512fc15ab362f413e49cc518,0x105682198324ce05697a0dd84f90568ee47602ac0c6200541c70447d3518dec3c947d02ad1f41b03748f249c00ad0558f2415a0aa47d20b07604e06a32470dec91c4008f0410c4c76a302ac1546f31ca17501568fa055a030e084f96989bcc762f514621bb05700ad,0x1036172853e07214cb518122d4614f82b411639c3708ec05326e427ca4920bc3be1dca03141ca000c806094141b2496b52d2024bd15906c8dd8b36038ac98f905bc5a002ac0f85d41dd20292380ad4008ea43045dc05693e41160ad16082a899c07646aa79d2383b9,0x127c8ee03604e02f71fb12380ad51d8ae0b941820498a65a8c07c40881c00ec5e827ca8509ea4118272c4125a91c0d528513f44f937e8f081545e827c9c10e083c249697b81148fa1e482b4dc428c03881b0dc43c9049b51815a09148e02b458291c049a428738071,0x10c005ba0bc6f62d513bc77c5a43e72024b48d46267202499c2b24048631c8c1b2696a431a8cd460c00e703186f203602b49f29fa1dc17003043b01d4202872c18282f39194144f538216d8784a1459597b8564b2603b238c772a0a4fd24709f28e314902a92386c6,0x12de0590dd904e049ac4166ca1441628510184ef27d1bd87605ee6a134594149fa48e02a87848f7047b91d82091c1e102289f24e07231fb1a8c6f251da044dae91c82705b899cc3d13e92ac0f61666a30a65656e4603b01c0bd04f950a0e70dd05ee2f71f389705ee,0x11e1024d02241169c8f096549fa25f86c1a8e82c] (by decide +kernel) hn hp trivial
def s4 : State := ⟨[222,220,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823220158c0c29450ba20bcdc83c63bfd972fffe4b115df20c740fa10d5c0d07070040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p4 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s4.OK f) :=
  refuteChunk s4 [s2,s1] [0x148e242815a4d76a30ee45701956a32030582a3b404a0289906c325f8b0412680a2ee13e4dae17a2e401d80d6d4615c02a82f4093374a4701263c2056b4d499c6e848e024c9603c91490ed4dd02c11e1289c5703b037486c8fe44c4056a0294262c12ee13e48220e7,0x10bd17200ec06c6a30ae01546e91d10f089720640bd9b309ae4ba505024c570a3a0569420dd23b115c02a9a8c2a00d5022c9a4d46047a8ec32a193374b5181266cd049823da7c08b37496c49743c20498f085709001e1023e09408e374b5181266cd049823da7c08b,0x125d2071018084374b44c75218d5098f2453e6e93820f240f64ce14fb5191ac17b14928e87487046a38ea1a7291540496302d03b115c16f8bac2b80c406087609fa0d92c1c364a000c02cd5a8c5ee0d906a0bdc6cc0498f045703b51d81c114744d727cce267106d7,0x13e027e899c1b21e12cd41564d20552490dd209303b02a965491b0caa46c4e4d0e5881299a8e28d7a112fc76a6e914f8e887840ad6a334709563b91dc8ee45702b225f8ee41542b20d9205166a4ce0d917b9224a3a382024c784d281d881f8760194404b44c97e909,0x29031dc240d028a3a4161bf477c91568901f164c3c93820b0566a8fa1e48ed81560aa48d8ae01542a225a8ac8772b402530664108d1b1dc8ac90286ec6199bac31481415902b520091b5952471428b10] (by decide +kernel) hn hp ⟨p2 hn hp,p1 hn hp,trivial⟩
def s5 : State := ⟨[240,221,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008a00006823080098c0da9420be243e5c8bdc3aed965fffe4ae0f7f21d7c0fa10d5c0a03074040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p5 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s5.OK f) :=
  refuteChunk s5 [] [0x1055a471a523bc1d49ba12380ab48e1b507522b20d90f0858291c05613990281b01df2cd89c091c04802b11f43c93f928514266d614605dc7920936a314249c06e93708a7da8c5c82e413807922c148e01c90186e81e49380bd0a1348e2cd923850941602b49ea411,0x116082ac11419425d02b566c6fd0c0a0045825ee6a3024cdd2d2969b285099a3b16949ba49609f63760ec4360d3647d0ac89ccb2669f92e83604e050a0a18126d46048a005a8c09337b131cdd26e927035181263b10568ef03504ba0d90b0585207e056b5181585ee,0x16a18a7d2386d11da8a78328b361e49380120b361e48b0542691c056a8e83641b04049b292380aa6a31bc81566d148e350d1f47d448e2c980fc3b1593131cdec6ca40482b49f44f56a3135d84c2990d8024c10ca144008218fe46e92e402405248011da02189c05c8,0xa3590288090569425a86a3b481a07124e2be69c81f81260914049bc80fcf5303f3518b905c82688ed45828fc14f972053ed46268824c9c009150a0e7c1087051608a7c9c0090] (by decide +kernel) hn hp trivial
def s6 : State := ⟨[214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823004038c0c29400ba24345c8bc07aed974fbfe4e5055f20c740fa10d5d0903070040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p6 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s6.OK f) :=
  refuteChunk s6 [] [0x136881dcb54b403688ec47620ad27c93e89eab403708ed52245c2484a030a301b22e42470ba69090d92cd89de70559b139564cb3669b28005703be0551bc80fc0773ea9720b904cc1da8b0542691c05694252125182e42ca9a8c08b04514612240ad28413d48222fb,0x10c90b0415a09361982b4b90a1461a2cd853e0ad48e2ca9a8c29f056bd0812208b04513e56801b048a8ac83600ab4049bd874905e51306814743be15624545640ab0d828501121b203b82a90128fa15c2024dec0aa2e106c96802c14049bd815a6f25932c98de4809,0x1044942015aa3b27a9c149deb26272bd414005ee1df13bc1549242e424909f207c160b0cc1541b237901f80ee6f650a1720b904cc1da8b04dd20720bb28512062c159b0f24582a1348e02b415a2c150a06492003bc05697212485c84800a38b902c14008ed453ea14,0x105513952382ac37624905823a94731b59880d2d400a0b09cc0e71df20450223b9382aca8772e4725602283640aa480c15c33219327c904476a81140a146123808f05530fc9de41128c06c8a3041107393d477839a146865520009369c82450226f650a0e8812608b,0x12d2238c30c18050a1380bdca0a40235183200936a328e98504f51cd0a6015aa141df0239400c1082f024d474508208a80077cb3662006c10580e76a33518582d4615f02b0dac2b8049aca81220790560ae03646d6284139815470441602a89de8e627524912384ea,0x127d1c10bac1a840a28e877282c2f106890280ad48d93e877c1aa03c824c0ee3be1cd30d0126924056ac7c77c1aa6a30ec587e91b0c6824d66c0912778218b90a144089bd853e39a6a32850a100ad51d93d498809304516d876ca143822cac56408f40206c0582093,0x4dec4bf1dc8b041548145a013e96800ad] (by decide +kernel) hn hp trivial
def s7 : State := ⟨[208,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823100018c2c69400bb20345c83dcbaad940fbce5e00d5f318748fa14d5c4803070040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p7 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s7.OK f) :=
  refuteChunk s7 [] [0x10738becdd03bc48e1ba01563c248e0f245820ac27312d47783a937402a923891c1e48b041584e617d839cdfa18a26906c89d42b8056024ce082c1374866475a3a90d82cd5c982c1056205144e2c14061ba43603c24062d009de2c1056039d23890c055a0509ea411,0x125d1ba5a6c3bc15912e81586ca15902ac97407d0d830a1a6c1aa04992e98804ba1de02ad66c91c06928e89a43c226902196540764719b580fc4a659527e8772d272f106c89f24ce1de349c9a40ac14c82b0768d344008ac918417713d865497e0ac15906c83540ab,0x127a93991f808a05606543641aa25302a83324ba2e03519c906d6151b4d18806d669b12e87780ab59b24705704e6160a4701ced460cc86549de1b203e06c8dac0ac27331009de91c3762004bc49241608ea5a5a80140a13981ce0d125d02b05701b2048064058207e,0x127a83494764ea0d924701541aa3748b0450c4ce049b5192382c10562050dfc3b91da02b015480969a06c81541b037f0ae10221b048e0b041580e715c0ee4dfc3b90d5134966a09140893489f23bc40893bc582811284039c158a3b073a4312060e740a17a0122804,0x1408934853a2b227c8a88772b1f0d5246d66a4d205635190228142690f089de9c62e102ad44c2a20420ee49a4b1f1590ef1012d274088ac83644f90d813481223c22690219a843b968fac7c9a42b20d535083540930488654158d390d50181a4eb3505593e50220e7,0x8b041582b248e0a581583b93e71bf41544ef40493387724f958801e47624ef0c01ba099c7be1df24301580e740482ad21881427d350c5641b20d813e85f64f5] (by decide +kernel) hn hp trivial
def s8 : State := ⟨[221,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823080098c0c29420ba203e5c83d03aed961fffe4ae0f7f2097c0fa10d5c0a03070040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p8 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s8.OK f) :=
  refuteChunk s8 [s5] [0x12701ba50586e81de1381a823c9160a8c54264e00c31ba49c08fc37b0f2458291c0569fc815a2b840e205078480a03802b41582c13f9131015a2b81de0ef03501a01e120280e00ad0560b049743c215c0f085822c1366024c0df05e2088a4815a5e2056039c1562fb,0x115f1426710814073a49cb7c09151834d85641b040a28e857082c1d48244dd0d4669b0ac83608146a306c857082c1d682451f459215c1ba0fd8e482c90ef0564d4615c06c01ce91c2668ed94741826968b04e08a3b7262c1477c19037f200587c4cc3e72471a34801,0x150c1bac5582c126ba8507626ec69cb07164cd416a085dc15a2c127312e81566e21e48b0586a19504982b415ad292580b045582b80550ea49c029f255b4d89743b16909bd8dd23c92558a7c7620ad0559399e9e91c6208f247628fa048a4311f43b937b20711f4804,0x10499b890140903749ba09c03c91e49ba587a4e01de20b1a8c2c10559bf432408a2730f081587f205682b10142c12f70a6873818250a0244582c35056b4d9428c353ce01dd1d06e937b1ba5a8c4e01e4b0d415a0ab6149b883603a915c02b49ccd27035a3581266fd,0x12f734d8752d4615c02b12384e61d89bd815491c0c08b04bdc91c273039cdac0e705582452188fa1dc9bd90388fa4020af89ead46160acad2380ad51d9ed815a8fa6a30e3c1122b248e4178de44f56a30b054764f52088a49a8c2926a32310de64d747d022c2c828c,0xb519a4eb36] (by decide +kernel) hn hp ⟨p5 hn hp,trivial⟩
def s9 : State := ⟨[209,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823080018c8c29400baa0345c83ea3aad940ffde4a03d5f2c8761fa10d7c2803070040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p9 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s9.OK f) :=
  refuteChunk s9 [] [0x127790454605e22088ae01223c9048b518dec2861dc8f045708d13748a18762d464060a1876a4111e08ae1a8c3b40d913ac5704e515c02449ca2be208a898784d392730f083284e51e49789a584e61e10ae0fe46e9149024c9742c120893ad4140931e1024015a4d7,0x12f113ad0023ba05520b09c080427593e41a44eb056b47c0fa4ef1db02b40f63b546e02a9a264f948d9b8876c4ab5950ed876218d6a30ac9476801048a0116200930488bec9d69095952ca897e91b4848ee43645e227c9bd81a4d47361acd5a1a5e227c93ac1a44f9,0x125a97891a80711cfa3505641950c493e50181954808ac8122d46689064c57c1a60480ab015aa1317da0501224f90568ac8dc40932700a607840ad160a4054289da40a1b7876a4f906924b49f24e51e4864c1225e80550f0831a7ec2f42024d5a4d125c0ee815a814,0x116093bda8c4ef14f8a780fc6e9160824cfe46cc4fa8a645642be0458b041261940568af8122a09056823d66c4ef275a071028a130568b049f24eb40a23e12482b26890a783043c2056a8e85581b269f23522c4d3e82534f81266e461e8ed494c18961ea4051a85e2,0x22b20c70ef0dec2be06902a8328d3a1cd17212124a659523f032a07768693e523829e250865412629f0bd01c96204f90693519ea8195277bd5032a801049b518bd03bc6a313bc5820d22088bec8220d23748ac81a409314fa8ece0a5b43630ed453ca13] (by decide +kernel) hn hp trivial
def s10 : State := ⟨[220,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823020118c0c29440ba203cdc83c63bfd960fffe4a1155f208740fa10d5c0c07070040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p10 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s10.OK f) :=
  refuteChunk s10 [s4,s3] [0x1505177164c3c259520510226f640092fdc3ca0a37482a85701b014f864c15a2b86a3024c1226d15a013bc9eab2637496f03604ef3748b049deb260498f081540ad79d0228dd25c803b05e8b54a14049b51812218003b1720b54a142f413bc9ea411073ce267102fb,0x127a9b785641aa2eb05ec9724ba2f4024c7840aa36b8a7c15a2b81d202b55f439e1491b5cd6808a58802b40ec07258f967c0ec17a2d52850126d4604882a9a8c37f0bbc12de8418d6a182b4154d4659502b49f41aa82f0ee81542b20d5022cdbc4eb28420249ded36,0x10568e7815a7da03e17202f408a5881ba5e847b6056aca899cd4604893bc9f4e4650917b9880a122f71fb164c5b62779c10784e4a04996a9a4839a2e40228b902962d52cd8fd41802e406809de19450931014245ee40206c14281b04089bd8dec5aa0d82024dec4fa,0x1160b4e40f8b26049a4290020ab59b0ee45702ac1dd0ea45641a80459bb09cc3c258f8ee4156093048940c36070404230fc1543c227006507841b069696da2c2c27400b4b566c0aa2622cd81542b837997703605d61dd13bc9523c203b2cd8154b2a40a0ec41163a4,0x136d0f2432618d619823c7743ae] (by decide +kernel) hn hp ⟨p4 hn hp,p3 hn hp,trivial⟩
def s11 : State := ⟨[111,121,230,169,204,203,190,165,229,248,261,278],0x200800000802008a00804023280a18c0c01402baa0347c8bc03aad9c0fbe24a0855fa48760da94ddc090307084042220123000c1000c3000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p11 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s11.OK f) :=
  refuteChunk s11 [] [0x125a8ee47843be2e401f8a100e70680ed458809340513bc1a00d007382b4dd2d2d26b1c1432819404101f966c50820a9358154d3903f34e47722c40ca0ed4bdc19226b02b45704d20560ae0dfcc3f056b4e81546c60569b1876a6e261f82b5a740aa15c0ef0364411,0x14060334b8480c27aa8c49de4ef03e92516343c12da93bc7822c41da8b047841a048e13bc7822c42778f045880e70668b1076a8140668f08dd25cd5928b0587e07a2e6ac6876a5ee27783349ea39c0bc02b0bb82c4056205019a2c405613ac15429e25f8ee411e29e,0x11dc8ef94147042e406c102880c696a030b5470440e2030bdc4ef27ac1749881b050a0b04e0a4ef40a0ee5e823be055350476a9ff2670ed415a3b5160acd89880ad68d0b0415a5c83829b28de49120c91f680f45c850a17b8a104f517d83354283c11e08ae07601b2,0x11548f049ac4d61dc8b116349273e72471a822c11da8b1142691c05682a85f670404113583284c40d813bc7720931dc8f0966c0aa40a28e901850827793d40f43c104781e877c2c41dca4541542ac1e08ec16343c115c06c8e083a851d20283009122ee13e45f64ef,0x12e68ed522a0cd717acac0f43b50498bec19a29d03ea8ec9883b027313e5c604f948ab518582b3b16082a8e084ef58a86c10184f50738bec19e2fb28e83350223b815606985883b9055350476a2c11da8b1058229e0ca135876a08f1da8b1142691c05693d5e823c2,0x128413ac1a24eb0668b045524bf0c11b0c91e4bf0a181f4a120cf61a0335a1a4ef2cea045476e2f] (by decide +kernel) hn hp trivial
def s12 : State := ⟨[183,121,230,169,204,203,190,165,229,248,261,278],0x800000002008800a04023000a18c0c21400baa03c5c8bc03aad96cfbe66a2855fe08fc9da93d5c0c0b27085042220181000c000003000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p12 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s12.OK f) :=
  refuteChunk s12 [] [0x117d8ac8dac0e717d93e521850827d20318805d40d902112141a603e13a89c019203e17b8dc41901621b889a4a3a3749b8877c09369c9c109ae093277a8ec9f24eb37493e40c84d213c817d212d2950a10445f64d249213494284d249213494282c10d90ec45640d1,0x14860ec49c02c43712c8147649e1d8824cdd25c81e113345886e21608ac872016404593341226f348606489d4a000c9024432408f28c12a0de64f92088bed22a19437997a09d65081d813a8b784ea0c9146095090c2700ec45886e237997a09f24111d8a4307622c4,0x138213488220cd25582107626e947d135cdd809148620512384b01d8a4305884d7] (by decide +kernel) hn hp trivial
def s13 : State := ⟨[137,30,251,230,169,204,203,190,165,229,248,261,278],0x40000000100001040000000050080000008a050060a3400238cac1161cba0037fc83c03bed9f0fbfa6a605df24836eda18d7c2a072708494a0e01010300004802000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p13 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s13.OK f) :=
  refuteChunk s13 [] [0x15a028e9028d462778ee4126d4637913bc15a1b003b93396546c30488ef0320c3414f0a005820ad61f06c0b5429e149351877ca1451d02a8988b2a40a0e881204ef27f93d56600e759520247726fe6a31bc89701b037f146077207727f94601ce2fb17d839ca3a0cd,0x10d8247121451850a2070bdc7ec71c1b29a7c6ca0b320441262c16a30a7d42851827a9bb095008a15c0240ba00720498ee5a8cb302f70ae01163b91dc9bd81260911d40ee47606f6267024d660b2540a16401264bf3ec82b01269fa59801d0bb84f917d9bd89caa3a,0x114f13452383c905682a835019436520710287053829b0c9cc7e437f24289c03c91620b05a8c2b8055039d68009359806c0784a1425d0f081164ef0738ed415505748520302c81a02e202b457009003ab518bdc5b11c3824cfc26e427793d453c0932622cc1028b30,0x28ea1dc02281540913ea89cc09a04a26612783606f646a1bd9eb249d17d93d49ea91c37b0f25a683c9] (by decide +kernel) hn hp trivial
def s14 : State := ⟨[222,220,56,251,230,169,204,203,190,165,229,248,261,278],0x10000000040000410000000014009900004023400378d0c1165cba05bfdc83c63bfd9f2fffe4b335df20c769da9cd7cad070708484a0201010080040000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p14 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s14.OK f) :=
  refuteChunk s14 [] [0x150a0f0876ad2005602a9a8c4ce5952850354d1357d35190224ce1608ae056437e1561ef9e8cf370cabd180fc4d2055352cdd2a3b05693389882b815635187724cd6a30ae00fc4ce4049fa47726ca056a8ecda205e1620a21426811689a828bb80ad25fa0289f20e7,0x116082a90220913611ee0fa23b9048a010d840916a324490144f926728eda8c4c41dca85121891c1e102b01543c259db51832ad131e12ced5f4d46408a84d0144f940486545823c9160a8ec7720934089339428b2a48e1b5c9703b92e52cc07503b940493e4bb8b2a,0x140e0ea1a8ca145a02c94b9491c2e512e07726d41c51f447722b84fd0e29ea609340a13e499c81c1d43519a6a1aa1dc2024928d4640201d89f22c4408b51856405a3f0b518bac1950bd13e40fc8142eb172965407d1620ab09de0aa05682b45882c13f48ef810c79e,0x15a00b100fa4c447186c96548e31e101f56763a214b3d4c0f2b2a50a0ef8154a0040513e56769094048ef81544f92623518fd23b925d0ac85884ce50506c8bdc4bf1e48ee45702b22e406c8bdc91251d30fc5827e91e106a94282c4160a471214b301622471038814,0x24d21511348b888142e206281544d226213e40ed16205520505643b8] (by decide +kernel) hn hp trivial
def s15 : State := ⟨[56,251,230,169,204,203,190,165,229,248,261,278],0x10000000040000410000000014008800004023400238d0c1160cba0437dc83c03bed9f0fbfa4a0055f208369da90d7ca8030708484a0201010080040000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p15 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s15.OK f) :=
  refuteChunk s15 [s14] [0x11cd1b5832a077055024c77cd13049b51899c07440886a81263be160a8501226f61593d540ee1921db023d0580e72758244e0aa3b03d8654b901b250a20456564bf5950a34570b2a27582440ee3b938282450222ac14d01dd02851827f94601ce2fb17d839ca3a0cd,0x151d2c8077c6f6160824d654c28162351cb544ef03b9b6c58209302934816540566a302ac154e3d59593bdea604882f23f079215b1dc8e99428b2a267065453e2c46a382b00ee4eb048a8505704e682f0ac947408e4860ac872c3b50551bf87721aa0569bf85823b5,0x104517a09740931e127680ec0aa4718ee5022a1448e06a85702b228c166012207e1c62800b540ad15c0ed56564ef3f60ae05646ec27002b45707ec1590158b5c2c10b424700e49030568b04126a1428c13ae7102fb0260648dec9272570eb477c1927a8178902882c,0x13f6023c11c2b20d5138011e3c20ca13101260aa50a27c0354a0a57d0f090280e76a302440fcc28374a800b900ad15c0ed51c6190056a028524a144062cac9de4eb262024c154a143ec86a9414afa1e120509740931608f08b764f961f8b040ec0aa0d5013c9304f9,0x14938ac924e2c41608ac90122fb4750ee01140aa36d93981221a225434ec792d3b4061b6cb882fb40897109cc0e71620b054764e003b0f083282a226224005884bf1e120514143c2] (by decide +kernel) hn hp ⟨p14 hn hp,trivial⟩
def s16 : State := ⟨[43,251,230,169,204,203,190,165,229,248,261,278],0x20000000080000820000000028000008800006823000238c0c1160cba8037dc83c03bed9f0fbfa4a0055f208369da11d7ca8035708484a0201010000040000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p16 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s16.OK f) :=
  refuteChunk s16 [] [0x114f8e68b9005605502b542807704993bc0a42760bc0148158f532730ef946019216217200fc29e14c13bc7341aa0b40b0415a0ac50a0ef9438c401df20501200aa50a200876c4eb073acac3243bc2f11bf944c29a03ba05032051827f94601ce2fb17d839ca3a0cd,0x1056975920680914905e90082b82eb0ac8b944d70bb0f0815aa3b27c82a89de1761e102b4fd20aa1e102b11a84f926713101549fa40127e83644d21e102a87840ac05582a8126a145980ee41263b5151024c154b3b03a13e42f4d465180bec97a19269c93bc15a705,0x12f405a123807148182b458209350a14609d60902e528ed21891250a135c15a6fd14fa07099c91226712a00e41925090244bdc4f90390e902ec0ad2690e90310178055205099c0ac03913347708144089fa4dae8143f4839c9f21781e48e900ec07427c822c9a4181,0x10470ac85200aa0c82d001263c20bd024c0e4d46048039c324d4b8288a1c15a6d46850a7c0ea29648528715fe093143abfc126064031acac9de4eb69d0f090588f70478ac832807627ca4710086e91e1146147629f049abe942882c59593bcbdc5ca25c24709c05ca,0x20911590f09a4e2c1374a84c15892717d89e052008a0551c141221a80bc8178d947051620b05476a1c] (by decide +kernel) hn hp trivial
def s17 : State := ⟨[223,56,264,230,169,204,203,190,165,229,248,261,278],0x1000000104000001000000001400c8000048a3400438f0c0160cba0736dc87ccbeed9e0fbca4f407df218361dbd0d5ca983870840424241010080000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p17 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s17.OK f) :=
  refuteChunk s17 [] [0x116203352004f90739394ba02fb1db1ba16564a816202a819a4ff4719720a302c436a065497e07e1dab5189f20aa726351da8cb3526b839cdd04c450a0ef8a303be28c039c7523be06693fc19a29936a351830c0cd2d513bc332d4728c039c1262c41e102b5058a31,0x105524709fe6e2149247015a2c1049b519c988e30d9146019a50948e238c154b2a2670f0875a09303934e91dc91c04993387840ad47735181546db16202b45820e74161b8415a4a81da82185640aa382b4ec1542990568211c98d3a374122858808b50a13e49ae4a8,0x1073a0712384ef3829c1474451815906c922408940e4178e0a2b26a3822d2384ef1df14601ce1872da8a311f02a914920700c85b50bf85d415451d0738208d647f11622470a3a2fb066b4d00d23b50550ae015408b69d82a85321920568238ba891c2f113e419a8e3,0x89c0354b1048d9ba4988d47] (by decide +kernel) hn hp trivial
def s18 : State := ⟨[43,264,230,169,204,203,190,165,229,248,261,278],0x200000020800000200000000280000088000068a3000618f0c0140cba8134dc87ccbaed9e0fbc24b4055f208341db51d5ca903570840424241010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p18 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s18.OK f) :=
  refuteChunk s18 [] [0x102f0a209f22c107383487441992543d09a8c0aa0563d0830c90c05582a876c2be4010638784d47055aca91f44f9055351c3283c205693e415491b0568b043283c205535189742c405513310044cd48634b499c19026206640f609341602aa0bc0ad16081dc82a411,0x103b8ef85fc0d21e102b477208e26913e412629e6a5824c784b401e10651248b3b26905b81563c2160839da8e072049839c120b3005682407843be6a3a3e81ce0ad0558b049500aa056a4907240ad4160f0857007225c02b49500ab03b0a8078480249201eda962a2,0x10569ba0582d4669c8b1166082c1620638fc42c40ca0f0819a3b61d682a8d8c2b250a200819a4f92540ed81543b606693fc1081660b209cc5f62c427c82a92006e837481f87842c13f513bc7840ad41628c52240ad28427a01041864013d452122c40c80229654079,0x159d94205f60e706916a87243c248d9ba4988d47073a0b076c0aa0c71b69236f42159289853e4ef1df0becdd2a1705502081ce0843591fc458891c28e8bec19a2b814b02a85700aa045b4ec1543a20568240dd091c2f1062819a8e305524709fe8e31da824c0e4d47,0x15980bed66009015c0ae01260726a3b5187840900568228154b2b59286481140aa04813fd1f03c20ca02b41582c151d96a89f415e50a0f09a7cb26277a0b0784194374824c2c85b20bb02b4116b3048e24293f48142691fe89f25181cd0a496765080ca0a482f4190,0x5a7429e14c13bc7844ef14913fc1ce4e617d93981ce19451806385f64e60679fa8bc40ad5981c154766d10739c143202b804820456606ca26b93e5e8c0aa0450ae031409036513e56607f927ca04431c2c151d83360bc6f228e9bd815a3be1cb02b49c0809] (by decide +kernel) hn hp trivial
def s19 : State := ⟨[95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823000018c0c29400ba20345c83c03aad940fbc24a0055f208740fa10d5c0803070040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p19 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s19.OK f) :=
  refuteChunk s19 [s0,s7,s9,s6,s10,s8] [0x103b9690fd881c4060ae0b8451d4719fa8fd82fe2e43518ba629e0ca8a6052407b1dab0a18380861608bec1548fa1561709a8c16826206014280aa41606c0a302fb073a4545640aa0d91fb01545180d902a98801b040617205fc2fb17f0bec1541b20738340a120cd,0x1379175082a0d048602458800d00738bf81a00e70d90bf81a00e741606c85700ad0562c80fc82be056034019e7e415f249c55208a1da8bed8801b20d81708fc85c84939690a304ba1db0ae0dd01b20d8170811e2b22430e280e091c4050b0476a6db3510a4987ed46,0x114913587720aa26b02a80eef5126882b43643b91da865476a2fe406034075a0827a113e50584d648a86649ac3ad0ca9ba075a07e0d922c83225d315f1ba09d43bc03b8af8d9807e0568bf903880c0d8034144c0d00551ba09a209115c3519a8c90c3792bfc0fc7ce,0x105620b2710c3f03d974c9880771de24900f64c425d02452250573748ee49702860d901dc7724d60552d00dd23b936a060075a6e80d90ee49ac0aa69b1ba015407e584865477280c06882b49f282c26b13589886e217f034076a4ea07386c91884f9068c15c5243b5,0x115c13587843be056135924e4d60d817a10280aa04806507785080680ed457008b40513e41a44b80c685fc15a0ab2e981e432a08f26382451ac3b915182452060ab1518f081560911dca35812207d03d82a89882ac37f0ee49a24c449206300ec2ac0d90ee49a23c2,0x12750ee4dec81c47d034012280405513445586f306881ec3545d303c933453a3b54fd01f87522ac4788ab01a44cd1da86543222a337606c899a4ba0bf9bb03642a3069174c0f692d376034478419104992ac0f638a28413e45702fe15106340ec2b826b024097a18d,0x19c6ce3271738a9c48ec41564d647d020832819005682ac7500d2] (by decide +kernel) hn hp ⟨p0 hn hp,p7 hn hp,p9 hn hp,p6 hn hp,p10 hn hp,p8 hn hp,trivial⟩
def s20 : State := ⟨[264,230,169,204,203,190,165,229,248,261,278],0x88000048a3000418f0c0140cba0134dc87ccbaed9e0fbc24b4055f208340db50d5c2903070840424241010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p20 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s20.OK f) :=
  refuteChunk s20 [s18,s17] [0x105524487840ad4050b10b9a5cd05682ada8c6b27a11ba52184ef05693bda980ad160a449a982b84890bf92249121e10b109a40ac15c0f092242fe41602a87843be6a3a3e8b9a2c127c970851005f17f01905884f917f14212002c40ca02b41580e720a9046710d33,0x104102a96540ac59d8f085700e71e102b52183c26a38b0432a09316082b5a8c0e70560ae09a42b80c812e878429a2670ae0104e4c26701f89883be05539313f43b6055127476c0aa2cf0ee40e81826a335083280e7069351c9f20ad266a430b8e17f4890a14b844f9,0x15050ae14740ad2840bec1ce0d29c48a7c5320ad2843d1899cd0f35a3d087720ab0550b0500418e5951f680fc0ac055822da7e8020c728281040ac0552ca83200771df0bf81a429a61fa3f0156b1a04582092187e250a1bf87720ad1e130f96542c115c2491a8c0ab,0x10d002292146fd15c0ac90225aa3db024d0223c240613e89de6fd0ca28503040aa2d506087840ad04516a878419413986081545aa0c10f0815a08a48e2428fe40ad40897712484f928c12fc784d472e416a89f44fa0451420dd217a2e402a81145aa0c10f08974093,0x104702281580aa26702390222b86a302b058208e5982cd415881126913e566a7f916082b01146e104501dc1588f72671ba05820ac15c02194760cd0d0064011c08a0558a3012608a2671fc89cc29204982289cc2fb3f9024c34006c25d0a48fa28fc48e14254760ad,0x138296f07721a02d54178328b2b374a8285245b10499c1411608a27f93fc9de0e70c913985f6b2a0550ab16564ff17d939819e08b69d0ed412608e38282b5a8e08b51d8ae099c70526ba0449f2f46047022894c3b9] (by decide +kernel) hn hp ⟨p18 hn hp,p17 hn hp,trivial⟩
def s21 : State := ⟨[121,230,169,204,203,190,165,229,248,261,278],0x800000002008800804023000a18c0c01400baa0345c8bc03aad940fbe24a0855fa08740da90d5c080307084042220101000c000003000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p21 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s21.OK f) :=
  refuteChunk s21 [s11,s12] [0x11609fb05707d00d906a882228f06803356347ec15c02a95f22b259502a81a007e4938e749362713558e740fc1932dd839c19a80c272839c9f280c05523e963e4f940206c05f60cf17d947419a0d127c93948222b83820ae09d44f9066a0305700aa159351a710809,0x120a82b415938905593e52068fa2750ae11f40aa066a0105822b2281833458270426b83441560aa27cb0fc156c3505593e454690347d02b499a1b23f602ac364b1a57c9b181124ef69381f899a7c206693e53f4b2a0d90f09a4e4ab03e8a605244cd69392e85244be,0x14161358dd23b116093e51dc07e16213e51c608214601ec72ab402e40a307624f917f0b101ce0d02e4024ce08c3338283409f241525f81f858850817f039c1a080a04793103282c44050a49a8c0e72779358588298496b5189ac2980ca0b1099c192162034166c508,0x1401201019ad4c27582b16343c9066a8c49ea0ab0551fc41543c2269243082a6e96a32c94dfc41537486c98661951dc8b04bdc1920c60340bdc4d615c34e49ac3b915602085703c20458ee47841951e102189de3c225f82187727e11df23e8332d270cc824cdd2091,0x10d82c98e083ad26213bc784d461d693109de4c4277824cdd23ae06682a89ea81c1d22850e083c91e08a44dd23a11608f043646e91e480c80be05d1430eb4dd23ad0d8039d66a80c066b50850c2c138245941265b60d835081082981d486c01265cd27aa0709cc4d7,0x11e486c875a180374934899ce3e1d693389de3c20560b101584d2725a84c782f592672d012383c11e102b01ce0cd2700eb47923be04782b163e0842de131166ab350738ed0a300cd] (by decide +kernel) hn hp ⟨p11 hn hp,p12 hn hp,trivial⟩
def s22 : State := ⟨[251,230,169,204,203,190,165,229,248,261,278],0x8800004023000238c0c1160cba0037dc83c03bed9f0fbfa4a0055f208368da10d7c28030708484a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p22 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s22.OK f) :=
  refuteChunk s22 [s13,s16,s15] [0x148a82a987e4ef1dc9bf858229e37b0b049de1950c5ad014741aa1cb0ed40fc079408a044dfc3b60d82cecdd2aff05530fc9caa0a15901dd680b3b61f1bf5a8eb2a40a039c7729151dc8a5c52207961f8ed60b705b03c8ee40ee07417d8bec1ce51d066ce21476d26,0x1408861c1ced2d1340ee4988b305982850b6c814408a430d645cd160821810881103eacc0360a14043021076a81148e2428a308e6038823d0388140430b101541a237606049f20aa03e96ec784d351e101e40e83c2055061c5880aa6a31fa49f23b91590bec9ca183,0x126b81f40f8d270d80ee522a2830d812a00e618936a0a814740ac26ba84c19a2fb1cd823d87e814277ad0165705437e93bc316b40595861c7845b61dca4040e608650a02190222c4374ad009de07d6a30f0811e4ef2e38ed56808140b082a82e66e927786a812608b,0x1277a02432a6d61621bf9a265ab59501440fc07c592ad009983b605601dd4264f50668ac8122d1b15101f5214af41e48f094266f614f0b040e40ad1621ba40faa13056245587a4c81df02a89f2c3d14b2cec9f22871e4a3510144f92540a89a3680927c97410144f9,0xce2a71280a0c10a649de07c50993d564080c27793bcde45dc16213bc0fc07c5099bd81222a21db02ad65680a] (by decide +kernel) hn hp ⟨p13 hn hp,p16 hn hp,p15 hn hp,trivial⟩
def s23 : State := ⟨[220,194,231,169,204,203,190,165,229,248,261,278],0x8800004423000119a0c01442ba003d9b8cc67eff4caffea7e1171ba187e0bb11d5c0c06868040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p23 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s23.OK f) :=
  refuteChunk s23 [] [0x157d13a8e10a2603e1c11a7c07c3821751236297148a449202d3f60f0ae12364d250981f8e08a3a0412d000ec0760c434a00fc3b94850f094282980452429a843c91dca3e078471d40502a98680862da017476a07e59994608282b23920ae186841428482b49ea408,0x10481be80f8d4b382134852e91b4891fc474239026702a92122b805681f1a963b90551c1168007d5099c900fcb4050e0ec16802a20d80ee4918a3a4660ee5214a1305539320bc3c20499ba4154c334fb2ccc126b2a50a0f09a4e8ef48482b522419014ba3e92000aa,0x159b28e92147080482820e10b363640ab14100900c81ba45707243921ba415a4e027aa84cd8a7040551ba56804ea0559ba09d40ab15105e94287081c817080fc3ad50a0ed4750a2604101f94285c2687284dc3ca1451d02ac7721b282701edc3ca1305528e83044e0,0x12dd064925a4c40410a440d60700348ed41047f91488209202a180d81aec31847d692a8e91f06cc04223e0e084ea59b0f081547040c428e94105d44891c10dd01883920ec05443b95092c543084ce51d0ee40f2a1251d1c109c07081e12820e10192056a3a9a2ed47,0x13de1be87705d32702454e484c93820f08ba607a] (by decide +kernel) hn hp trivial
def s24 : State := ⟨[212,206,231,169,204,203,190,165,229,248,261,278],0x8800004023410018a0d05402be10351a8dd4feaf4c7fefa7fe05bbe19b40be10d5d0c02868040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p24 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s24.OK f) :=
  refuteChunk s24 [] [0x1048bd5479281425302283408ef4779f387928141e486a1656e3e4603520f9c3b60c5310167c1711e4a49c532c3e59f3d19eaa7ce6a092d567c5be58a9f381548140551f3876a0aa40e2cac7741920c8207031851b1b70ee831851b59f242876c0aa41610503d8724,0x105506a03443b059f1aecf4c3ba35a0f2476c1a20552428d984a40550ee91a80aa4660a7c53e3c96a18ee8344c261db06201091651db06c12143b60d102a9038c4020a06490382a905534fc5461a040e2cf832481c154b5310380aa14b02a83006da4051710d782b2,0x162023e0dbc51b5998af87920901db0630a364d272023e07741a615f1bb034c5d415f07b015a2ac0d40ed90380aa60727407601847a101c80be0585fa1711e845a07a0b93076c0aa36482a9c7d1650550ee9a860aa4e802a812305c5958ee83181b00d806a03440aa,0x10d42071c4905c0d43100b7c3b404892e855815c6a406a102829f595aca9c8cd486a09b91a64a3126716f91f04ce1e48f241222a9518b5310383b628da8c4558d4c1e4946d0582ac518946c8283be61a064903881c59b105077c1ec1e48ef92140900461fa49608f8,0x105602a85581a647e1b204d051b03e0ef83d8414574a0700f60745099b30a3681c5098f24772d48493a0703d81a620a30d0120e4c0c92cacdc809140e35218681922da0e508283be61f0ef9656c3f048a4303d82be3842070154d3f40e2ccd462b3641628c455881c] (by decide +kernel) hn hp trivial
def s25 : State := ⟨[257,206,231,169,204,203,190,165,229,248,261,278],0x8800004023620018b0d0d40abe28351e8df0febf4c4fffa7e405bbe09348ba10d5d8802868040622201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p25 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s25.OK f) :=
  refuteChunk s25 [] [0x11c630d22c8b3636d8ed40785ae2500a5876a1760b428285822687aaa7b00fcc348b22368f906b88b0851c7423b582a1b19ea65ae2621c758680ad38220709f429059016b8f903886201f3876c19205682198684fa827393164070847c0f247723be27d20b08280cf,0x1620310076c09304886a87926ef20a13fce4881c377b504e0870424e1325a966e41e48ef81581a21db13fce4851b20a02b41542c10f33d3d1de71d1dc06c015481c0c91ba166cc341dc9ba072104e1dc9ba03101841df38e056408c15c0229868b3661a23880ec2c1,0x18b0aca858218e04101f8742b405a0175091e1888b2b92967d1616141fb01540aa27fbd3cfd851b05682a85823ba59b13fc57051b16082b49fe4ff16082b415470415c35210283b63822cd815a7041df0ed966c19205682aca3641416082b43cc3c90c40f243443b6,0xacf8120093039b521a827d5366024c53ee4c1db02422cab40406146e2cae4a6a40240d983b514f024c736d35049821876ac1c3f60ed453e09305693fc1080906a402b4154b3627f8b050146e4156309c2ea0ad] (by decide +kernel) hn hp trivial
def s26 : State := ⟨[251,220,222,231,169,204,203,190,165,229,248,261,278],0x8800004023000378a0c1165eba05bf9a8dc67fff4dafffe7ff35bbe0c768ba10d7c0d078680484a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p26 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s26.OK f) :=
  refuteChunk s26 [] [0x1484935c582299131024da1a6c35099c113f43c24849f4477228301b0ed9a4e7e95098644784262049b49c582f461e48f089a47c82ea24250140ad5828ae015449e0c00ea05708fa6a58ae052e0ad16092789ae0ab3821c107841aa1e116d05820aa4052be89d4708,0x102686c02c87d06939ebc0a8483141350c9a46bc48481e899cd0a7161f41414a001d08e24354b33484b5093ec07e7aa9fc9428d274f805f0fa04ce595351d4267e93e8a42871a7c92c9024d654d474051750304e4a59aa3bc12629e04992fc32a7041e1349d6666ef,0x14fd24251de3c26a381d8fa22836938f241264931e48b052123c26a381d8fd228372638f90140ad0498b0432a7d04052c7d2122686a382a93ec07d2ea13489288f769386c9676d0d4fd06c9a1a9f00c105f099ca0a6892308fa07c62ea13482f83c91dc824c99c1b2,0x12dd824d0149094010a14fa217c1dc8ea91eef557a145945440931e49fa5ea65d445f824c7927e926706454624bf0d90e840ec1b21d6a42566a4a61d50ef9a6a3c90499fa499c19148523bc0e27e914fc5900ecb1f6a3a028d9807d50a2cd453c09325f9c10784704,0x125fa008710b2a4eda32cfa23b90d941641263b903a01290049fa13b3d0a0b2f537a10ee4364a133f49311e843c90cab8c166ae4c1e10f0858207d7a1284c7920ac36db49163ed20484a0281547d12d38a3c2eea130ba93349881b203a01d87424ce69aa42566a7d1,0x12728ac81547040c5139415a4ce] (by decide +kernel) hn hp trivial
def s27 : State := ⟨[181,220,222,231,169,204,203,190,165,229,248,261,278],0x8800804023002158a0c81452ba02bd9a8cc67fff4f2ffe67ff159bf0c7e0ba50fdc0d47868041420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p27 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s27.OK f) :=
  refuteChunk s27 [] [0x11e105f098807a2dd8a5d2369122d486440ec17a14885e900807e699b4cd00807e1dcac420bab4048da4480ecb4059f20b10186e91b7ac94d782591dc8ee498890957309647106db1dc8e94742b3e160a33c30406b1431339eae91b686a38d1ba90959a97709a4704,0x115102449aea3050e13487845d42db01f835cd271e106c89a43c251828980fcb401e127e812205f2690b047840820472871460a262eb06c810408e50e17580ec07e595349964aa305132ccc31ab30582a4489a4a2660f02440f205f16086c80ec7e13e881f4516d4d,0x14808ee5a4e80c25f8a890383b90cca4047842a269a824505881c7a820701205ee1dca40566018d40e0a7c53e3b561386640f81b201981880d63b90c1349c74829f1dc81f8772091582a8994744d72690ee45443b9] (by decide +kernel) hn hp trivial
def s28 : State := ⟨[209,225,222,231,169,204,203,190,165,229,248,261,278],0x8800004023080058a0c21412baa2bd9a9ce6fbbf5c3fede7fe2dbbbcc368ba10d7c2923a68040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p28 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s28.OK f) :=
  refuteChunk s28 [] [0x10d82c24784d275981fe560a2807ac81dc2ea6fe0a3b51c7421b21d28e84154d471db0961a8e14b0bca3bcdfad48693b4d43607b33cd8dcda8ed4b69d824d3ced271e48ee4fba4bf03f351c3549e71dcb520dfad0c3eeb4ecdd08e30498b05a183b92dd82a94624ea,0x13778f084fe28c1db0b04dd014f3eeb4a02a207437081c4db6093599a00849606b1d68a305003c21db02a8faa1793ee86a83603b603bac7497e28082bb4d494c1aa4779c15eb23b90d906c0742d3e69d06c163ed271d0ac2477c1b20bab480360b1f3fca00835428f,0x114f1ba012705d82e824c35407d25f96ec2fe5bb1dca3bcd5639b6a586c879239b1bb865479239b0cab49cb763c91e106a9676d0a1c3bd64772d48049b49cb760aa504851da8e8f31d28e8451e1b21d28e851e60aa6a3924c76ad470a585e51ded470d906c167c077,0x10d00a0d18e49e14f0a0da42a3a0480ee54260aa2eb064c116b406938f256661882530ee451e80426901f91f091214e8655a82804416246c6de6d769020b076a3a10ba8f247925e259ab504564d3b3f8b50453a0aa0550654dfb05d6069ba04ee0931608ee563a07b,0x13660244772a3a6a412ac7843b515c2d014746c5048068812008e2f10ae011ca261e10a885705e21df28e83242b81478efa2c427d0b3acce0bcf460bb86800ba81c4060175a900901dca8e91f06e90472cd51f05bb1548238570d2d3ee92fc0ee187141974093c3c2,0x151d17891de3b91d1a050784d481cf8245a9049e4681b316805d651d06c96806de51d0238768804518a87164c06036f024505881c25f8ef922409150e02393ce4bf] (by decide +kernel) hn hp trivial
def s29 : State := ⟨[136,260,222,231,169,204,203,190,165,229,248,261,278],0x100000008d0000412b80005ce4f01417ba00bd7accc47fbf4e1fece7fd059ba4cb40be10d5c19038e80404607010140a0001001800⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p29 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s29.OK f) :=
  refuteChunk s29 [] [0x11dca0b01546d72eb2d016800ad055344d4622912eb02b563a5d040a34ed68082c056822c32a9011dc82b415490105682a9028d2e4582050ff27f11e4b5049d4d3a3843521a1817c15c0ab011c3b90563465202a3126702b10280aa72702452020aa4061788e080cd,0x11dcb900558d193720ab011c6bc40616f8ba0195045a4040ee9010cab52cb6c2b80d906c857081c6a68a3076a5d603b310583a5d404781dc99c3994161771a7e6ef48927750086a82eb34eda325d6416022c7724cd416205079207715c3464bb83b53758f042f82b8,0x105534fc97e5dc15913a9a9a2be4160f2457c0ad37e9758122d487271759a905c426702a92022ac04886541225e26a41349a900911593521a980aa4fa9b791ba82c40a06a0344b3e1e082445580910d906c09ae6e10d906c035009141620307721b20d806a012280c,0x13843520bb82ac04896d8dd81b259f34fce48d484f11b785642ac40e2c3c1540711d2133497c912044a405a7e07447c02a90285dc38402a897e3c903a02a8792d2959f0f251f0b401e4a0b1018c0004517107703b038402a897e3c940634c82ea7f93f8b5045703b4,0x141620301547014818af81587042f106a0122e4c2ea2ca82f80892bc85f1236d484809bb099cd4c3f60ae033209140a02b41541a80551c20772e4e1dc823c5580912670ee43507e947c39383501a60d906c03163b90d806a034c2ac2ea2448b541a60d01b78bb8090,0x9bf41544cd69a1fe412281415934cd20282c68a0f251f0927] (by decide +kernel) hn hp trivial
def s30 : State := ⟨[266,260,222,231,169,204,203,190,165,229,248,261,278],0x880000c82b80405fa0f054b7be10bdbacfc47fbf5e1fec67fd059fa0c350be51d5c1943868040461611010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p30 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s30.OK f) :=
  refuteChunk s30 [] [0x1384175819a8f72df1338544e3c0489f903103c237f03341164bd46e8a883100cd2eb0ee411690a4611bf81540861560244e080ac3762070e103a1048a0701140860388e84ae481c38b03341547041db06492246fa1e10ae01583b9066a428dfc0ab1e482449c0a26,0x148502ac11c4ea1e1135c7842b84851720b6cb2640e1c1587e3b526692d078481c1562cf81223b627035209a47082670e901223901511fb096835e36612f5eaad3e1dc81f8156b4037f0ed9a52b25513a84d2143b924b06c20a01951db022e0a06cc7250ac85584bd,0x11db01dce080911e10ee43320cd0668ed924e5ee1e1033412207e3720aa411480a372175857c07e0488ac810c2ac40e38b8bdc2ac4851c20d981b01510ee41566cc0c41bf8d982a272630981563c948513a80e00910c12bfc3641b048606081560aa3e71ba5c5c194,0x104101f8b540ab59f349cbac09106681f9c9439e71f353415a0773fd1b6cba00917251b6c116e3e0550ab0772d4d066b929c943aa045acf901818849386510382ac0488ee419a0770ca8ed9a4eb2613881dc99a2ac4890f0819a6fe13881dd0183b95a00a8819a3b6,0x82ac1546fa2e52030ba00aa36f0ae015a1821d50a6450607403b0e785446cc72535212140cd1d50e8815406b2e21b252366ec6a69b2476c3aa7a8ac987841b21560244e100cd0ca01f8bac80c045b93121480c5a01741428194] (by decide +kernel) hn hp trivial
def s31 : State := ⟨[181,270,222,231,169,204,203,190,165,229,248,261,278],0x88008840a3402358a0c8b412ba42bd1adcd47bbf4e3fec67ff159bf0c3e0ba15fdc0947868141420301010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p31 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s31.OK f) :=
  refuteChunk s31 [] [0x11e10240772d330410ab1a7e29e2e12070bdc07b0d82cf9038a3a51302412362b80c80a5c51007a3820f09a962be0480ee473e2a903ea8701205ee2620ee5a4e804049a46c99c2a026906200f291b60f1310ba64c41608ee52362c12670b040f480a15c0f096800cd,0x115001f477229151d284d2362b869985e90084b837f3504772d4c480a8e81222a037f024544c3b515001f052e09126920307722b848d96307603b915c0a800fa9126868a45a98a3a518a46c784a3a15117094745a41460a18f9c1b01e11f3850c1b0049a8e8e088f7,0x10479311a186bb3fc823c11449f0479aecba84b340206c8782d0c1dcc15d66a3b90ca8ab0d56a26593060876c07e59f353432a6e83fcb0989521b00c006c875c1820908ee564c7c603f4178e0a07d4850ab1a826ef2de0ee47722a014b9b200f40911dc8ab09888df,0x11daa02832ad1a40601dcdfc1b214301703602a21dc81ecfd85ca51834d5a34b3e1d19b840f607703c86c80fc4d759f1bada7ed123fc935cb9aa1c0d901dda50afb047a424988d0c6a58f09a96d0c40538855f65dc6a3b88567c8f71daa8703640776942bec32849c,0x10d80ee4122a263e70e905444ce2ea0ef8320d282dd1c1477c1a80c901e9a7439c48606480f80914819348fd83a41dc977076a5dc481a0307603a84ed2448dd65dc402175899c3b04818ea0304a3a3e71c1476a3c21d68e843022ac03e0f085822ac2e6b4f878428f,0xa4303288fa] (by decide +kernel) hn hp trivial
def s32 : State := ⟨[225,222,231,169,204,203,190,165,229,248,261,278],0x8800004023000058a0c01412ba22bd9a9cc4fbbf5c3fec67fc25bbb0c348ba10d5c0923a68040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p32 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s32.OK f) :=
  refuteChunk s32 [s28] [0x148d8b041545ee2e98a58988a265952070e0a5a725c166c9884d61418a8903807e0c301dc0fcb407a528e944cb051513d64dd0b35369ac51a240636a39b846f6d4703f05351c6d355720a89eb2b1437430fc2d006803005fd628d471bdb430fba4cc1dc8f08e3a0cd,0x103281849721770ba82b05820ab27502a850c09103eb53147407e3822cd5a4e1995981c107844d61e105fc126d2751d1bbc582093693a8e92365cd0561b3c2e219459301f8558a3a1e11bf8772a1c37f346966a4a6382a8516603b937e8f089d46ef1e113a8126091,0x11463521a186b5726351cb7805f1608ee5a4e5c758839302ea6db6a40ed94127047261335a8607a696970099a3b61e11c109884bf4ff81ad628a316a39ba07922c179b85fd4124cd6a40665412d2d5981334b5a07e69d8a59a1e9e6613933453e7f137eb520dfa6c3,0x11e4b4b41161711dc02281547c825ab4ec3203b8599a49ce484ea9c406a01222be048a89d47418a0560af8e087f10c80229a8291b14e8ac8fe208a1de1fc453a0ac05592fda4e3c91e101f8dfcd48382349deb27f182b86081262c13821fe47428e32de0a085827f1,0x1048023853280c50e23e076a80414616d90188040c41b31462a3a1e102a924e1a80bc82445582be05635214741a80489c91426d4c1db0ac85580ac0450ed8dd66e4048a8c41540ac4719f84dc82b814e8a741560aa38402a91c67f13678f0457029d0560ac8154d41,0x270848d9708dc8d3259f0f0876a4b925aa3bd44e91b0cca07078429f1db0ed62caa0a1da8a7c3320910d40244e101a2] (by decide +kernel) hn hp ⟨p28 hn hp,trivial⟩
def s33 : State := ⟨[270,222,231,169,204,203,190,165,229,248,261,278],0x8800884023400358a0c0b412ba40bd1adcd47bbf4e1fec67fd159be0c340ba15d5c0907868040420301010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p33 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s33.OK f) :=
  refuteChunk s33 [s31] [0x1693b49cdfc4bf37434ec0c28fc37e8f089d44e057d864078291b4891770dd03c26939bbde8c1751e4b4689a43c268d01f51c43b90498b04dd628f3f481f5a1ad3b68613480eeaf04ed1750dde90a405242547419437e8f0812609148917347922c127002b6710724,0x11e112f547419451d0228d9208451d024499c90a40e23f00fcd270d513380bc3c26938ee53ce3c226735200fc6e236b2ca9a4e7f269a8a3dc9407e1e11bf455808e1e11bf4f9ce4a1e128e80f62871e128e92144b41e1024147490a50e0ab0e0a6e21e10a410388fc,0x10668a440f8d4b51d175852207c1e08ee52366eb48934ed680d4169da0310085dc6a58ee5414f557aa8f25a8ed3a1dab498d64d19480b4489a4c1e1e4a029a5a07d69320293b43b5480b4ec3645c801d06c1a964bf47781f566ad272702404772a1c47e0a64328a3a,0x10bf820899a91b056abf8e0905d0c01c100fab3e689174d4066da03f02b40d6d27055abf80fc7041e1024c78491b1e1024c75af4625f0f080f40ab59a82a8154afe38201f87843b504993352363c2693a80cdd22c157201dd40629e1609bf5a8e0ad03f02b10144ea,0x10498f0499a09303e81f14262c1056207015a2b205502b49c02b80552c183202b81c60ae11f02b80c80a5c15a4ea3840335400091056a07140080a048a0709d4814480b4c83205dc056a8e94240913820f08728d4851d1335236a3a0562031a980ad51d246de9c190,0x27055099fa4e08a3a1e11c1099a093] (by decide +kernel) hn hp ⟨p31 hn hp,trivial⟩
def s34 : State := ⟨[260,222,231,169,204,203,190,165,229,248,261,278],0x880000402b80005ca0f01417ba00bd3accc47fbf4e1fec67fc059ba0c340be10d5c1903868040460601010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p34 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s34.OK f) :=
  refuteChunk s34 [s29,s30] [0x11d0ad0032a8024162d0032a81426920b1a521950420a892029011e4934853e08b2ee175815a0aa40a1b2430217369b0ac90143c95a002b5a76b402eb34640ba07c3748e84ff20ad05523e0fe291b48da49c7722b814ead0167c0822690a752360ad066b506710a3a,0x11511c201544ac1dc85e90582a26130f241560aa37f249d1c629135d8a890585d61511644d767d04162330522b1269da0b0544b403f8a3e10140863f60f252129014801fa415ab2603e9348bb82885001c91018d3f0452404bb892740506282e6a135a017594126e9,0x11591758b884cd41620507920cd416202877282c0caa49d0586fe4162cf89583b903b177032ab4048da44831c07737f20b0dfc2b848da49c57029d1dc83340e8b3e7aa9c210043a10ca82b01140ac066a05015618e0558f2431c08b38082b501891240a2d00bb882c,0x1066a49c0f809150e0ac811818e2f70ed8bb85dc15f0ed89c02be2f10ed83243a6392309167c7c8484a0b0fd8c24599a0b0fa03b04160ae0dfc4c415c02a8bb82b248d833518429f1dc0f24e109124eea0b0bacd3b4163464bac82c0458ee5a7682c2561b5cbac7f9,0x33890d905f0b706fe48520b10584ea7258a405584b515c24281224e03828335058d4b0c412743643c103b35340f891b0669f385407050d40ed87822a003e0a7419a09125c13383509002f712e00ee81c066975124e18e382935c3503b606681e89a418e] (by decide +kernel) hn hp ⟨p29 hn hp,p30 hn hp,trivial⟩
def s35 : State := ⟨[195,222,231,169,204,203,190,165,229,248,261,278],0x8800004223000058a0c01432ba00bd1a8cc67bbf5e2ffc67f40fdba1c3c0bad0d7c0913868040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p35 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s35.OK f) :=
  refuteChunk s35 [] [0x11608ae050cb2537f1ba47724ce0d9065521280a2f70b053f40791dc82449d44d248da0100fc28346e92f453c3b91e11ba45823a216082b4dd25d314582b50142c103d174cdd22c10caad0015a1911d08eb501829e1d08ed5c5e1861da82b5a1a80a2f101f81580cd,0x12690f04582d4d1dc823875c6fe37f1bf49d490a14b02101223bc0560a75eb2d4803f289deb28fc2e382b00fc077253abb00e6c1b0be35205824d216082b123617c3820b05a902b20559c1094a3b93828b04ba66ef1dc8b04dfc6ef7a30ed0dfc3b45981bf8dd2d33,0x126901dc5826fe38205f0e0829d0c30ae07724b42de02385822a048512d00e8b3037eacc0968b3037e82249363b93f893489c049b2690ee4540f4604301f4b9ad334850eb49a4f5913f85f0122b253652c94e083c115935213f49270bd12e41265a40422c942f8704,0x18b2b4cc0fca1359f2cc077218269a92d11de80a48482b4e085ee69a12f9a767f959f01dcff2d3b049b4ecdde2c126b93a9a643b5699b49857070569d0ed4e0a4ea4851bf4bc49e52e41fe5a4e4e5160b51c58208b48502b41544a559806c0dfc6e903f1bf8e084bf,0x43143c137581f123691226206c92140aa59f0ee42f40740d8139415a0aa47c06c905881c1dc86c8d9e09325013112140ad2690b047841b21608f083643c24848ea815817c] (by decide +kernel) hn hp trivial
def s36 : State := ⟨[275,212,238,231,169,204,203,190,165,229,248,261,278],0x8a200041230d0418a2c1dc42ba52375b9cf4fbaf5f7fed67fe0d9ba58b40be50fdc0c02a78140420209090000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p36 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s36.OK f) :=
  refuteChunk s36 [] [0x11dc97501543b6691934811c81c27513389d42a24e40a889d408e5138ee5620a312670680950a316918240d8ab0514f8241a828fa6200ee43183b514b0a348dc08a6868a88318f4f05686301548041e09339a3418c03a9b1452c09015f0a7d6202b81560629680b3e,0x11df02390583b94161ee0dd63be264a46c78280a26482b411891b3790241a463c20568681058e4e15f0ae055807415035041204ce05534fd4268fc699205099c0aa2750f05a82a312648230b9aa313790ed5a7e3b905501f011cb053790ed50387b82ea1f38dd6d32,0x15a012f5058b400d802449d481c3618ab099c2ac40a2cd9a902b81dd24b474a07569f86310186fe03e8f047723c20c6203057c2b805617341046f214f82b49d44ce47d28c453e0ad27282a8772d2304828c56560ad0d020b1c9c8fa7179a787823b95778ee476c82c,0x12751c58120a13370ac40fd83c2267287057c7083ee172944c1a02649c2015a4ce1dc06c168019002f8a08b94d34047345011c05e02d31000bcc403721e983286ec1512d010583b90d802449d481c15f0a885702be0d70680e100ac1da06c0fd819458813a9680c40,0x12671b8431439c0551b903140746a0a44832807e056a07124e0ad2728ec80e82a94819f389caa3169fa4489740820551fb161429614805fc9d44ce4818f054623b9370934435ca2640a27fc1224ea14f8ed05102a21e10a205441a040e30d00fab351510ed053e81c,0x8f043263b01ce06210380aa] (by decide +kernel) hn hp trivial
def s37 : State := ⟨[260,212,238,231,169,204,203,190,165,229,248,261,278],0x880000402b81001ca0f0dc03ba54373bccc6ffbf5f7fed67fe051ba59b40be50d5c1c02878140460601010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p37 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s37.OK f) :=
  refuteChunk s37 [] [0x10d120b00ea8e30ccb530732b360d935314269270cc8ab14623ba6a08ee4b5cb2b2df0af964c2be1593531a90a31154b5301543c26198e2121282c2692374d84b4059301d8154c0c493ad0079282c1512fd0dae08b58fa028bb882c0551b096802b859f0ac89d481c,0x10550ae07723c237f16a81542b21b00ed85646e10c616a87846d71e10ed857018c2eb1af9a983c90563504dae3c9044b10010c2ac59f3530dd83c25999b305443c20d9242852282c35db098784d483610ac941082c0d92d016663b91dc8a887721b250906a0db41b2,0x12728af90140911561b6855890a1590218b6c4ce0550f245646cc6a60f245648d482d02a80b4c4151396c8564bf204481805648ef4ed284c1089123fd3d558806fe2d50a4415418c2e982a8772c3404335049d4b2b0550ae099c6e46990f04784b401329358b5418c,0x1518acd8d9818c055284c2f419905512fc1083c903782a830c2b861212b00e817a1e49770114b2a1e489a01542b80c62cf856492703f134566cd480561b9077419215f1bc9c9c09159f06307747b8056175811c6eb4051b0ce2c1920b882a8314bf40450ae0564d48,0x8f245644a6484a35057018c61a2cf8114d415998f0857c6de6a38ae0546b3e2ee13a834029b51893389920890ccad00720a313e7133968017a5a0097cb540aa0c6351c332299056824166c18647e1bac544b3e] (by decide +kernel) hn hp trivial
def s38 : State := ⟨[212,238,231,169,204,203,190,165,229,248,261,278],0x8800004023010018a0c0dc02ba50371b8cc4faaf5f7fed67fe051ba58b40be50d5c0c02878140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p38 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s38.OK f) :=
  refuteChunk s38 [s37,s36] [0x10d90ac922481c48924489a408903b02a85444d21dc06641542a21d2b4fd67c3b41dc0a7da824b525a82a83143b834d0630d769090c82448770b3e15906412249127200630daeb3e4890ae056481448906301543940cc82a896a0841e4b50d6803b415930c09d451b,0x15998f047721a80d92d0101829d37f01d80fca261560ab053a19515001e80f209050e20b0122074518acf85581a848928e853c07e1dc8ee40f290a0d920309a46e136f0af80bc2880d01bc83246f20452cf81588fc3841b78122b3e694a89ce48a2602d0ac85583c2,0x10552cf9214a3a37216f94746cc055240499cb203fd20b143890a41612e036490a0d827f897a82c5a01b3032aa276a420b05641b05a01b31a86b360c9a8c5614d363761b7878481c3660a745583b90cc8630ba81b23660ee411c6e42670ed16802a2258022811cc40,0x126b2cf95f8b4037935045465dc1e1065166a2a204234c899214403f06301542a214c9b68792e4659b1b68e103c960c0e50158e4e267202903938859f1b3054439459b0654120d475a01c20e107ce2df0ee4558090056a00922408937224485589013fd1fe8d988f8,0x33894852c54e0a4ea03f342944c8041e141692144e00430ea167c2963841b900fc4d60ca2898154d3b5932010e10b1003d2cf85442b83841338bb83b80d82008bac3b00c82ccc57c6d7] (by decide +kernel) hn hp ⟨p37 hn hp,p36 hn hp,trivial⟩
def s39 : State := ⟨[223,238,231,169,204,203,190,165,229,248,261,278],0x8800004023000038a0c09c0aba52371a8de0feaf5d7ffd67f4079ba58360ba50d5c0882878140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p39 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s39.OK f) :=
  refuteChunk s39 [] [0x1056a49c10407e1d08ed567c9272e9accd1cc8042e982b41542c11561358e0a07e2670f089923be15606a92364d205517a125a5ee4892c4029a4d661981f9a84d1b0d52ccd63a3c22e012fc0c61671da81f9620b202e99bdc9ac5c703f0e8476a7040550b04dfa0cd,0x12cb93300f2d4715601f9680d271cd0e2415ad3a58901dda40afc03f349c15a92d03b8f089a280404101f968092704101f87421b20ca86c0532079696a80d1f80aa03f098853207903f351da4e6f72688b041580aa05602a9a4a077496a46d25a5e805534e925a91b,0x103ca8e98808023618a6d654175513a84cdfa9e703b01c476a09050e144d0580935950a7da8eb2a5099bf4a264e559b3520bd0d27038a40525a7e91609ba0a36513272b4ed44cb3648094250585ee0c3a84dc7ab360baa84d0146fd59b242946251b284939415a4ff,0x1362a428dd63b65a01b9077c0901da865546282c1e1024c0b0b3e0480f080fa0773eab504a26e4c3661b30a360906a3824c120e4c4730169a32ae104992b0120e4c366144c76ab366a42cd9a826f74851fc56660776939bdc2eab404730ed9c94d487ab81f4746d48,0x8af8dd02be05501dca36b36518a428dc8b2b] (by decide +kernel) hn hp trivial
def s40 : State := ⟨[191,212,242,231,169,204,203,190,165,229,248,261,278],0x8800006023010018a0cc5602fa13359a9ce47aff4cffed67ff257faddb52be1cd5c2c02969050420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p40 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s40.OK f) :=
  refuteChunk s40 [] [0x16851b3100851b4779fc8d7018c1c88174db6a142d50e107748e626702080b80561dd1b30e0a80459b0ed95de6f22eb12e0a363be0c92c69e82d174778a28324d0a40223bcfe46b80c60ac81088ef2620f087748e626701703281321dd3428e0a80459b2899438708,0x13ee9f31882a273da240476ab3e28dac50daed1759b2c1547451b1dc061012007259b2cad680195518b51c99c1b235d96ec10c5c804301f166cb0551d1720760b3e5139b09a8e29f28da8c40ea3a369005d40f890a5930ac83600ad0d802a9634f4168ba3bde82a31,0x5a4007d36bac994745ca] (by decide +kernel) hn hp trivial
def s41 : State := ⟨[224,221,242,231,169,204,203,190,165,229,248,261,278],0x8800004023000098a0cc1426fa0bbf1a9cf87aff4edffde7ee0f7ba4d3d0ba14d5c0a42c69050420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p41 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s41.OK f) :=
  refuteChunk s41 [] [0x159830d03541921dd1bc89ccb1a59028009ea4d648a93d4998b363740f052147e91592cd8b482be1dd0a0da867f113881803404b002e92ac2ec05f02e9b84b54d4d699a4294262c1256024c340d3a1dd2ca12144f5599854c0f64d62e993d52146e85099bc8e4851b,0x159b1c116667048281fb162a3b55999c10de429e5099c9076c2c159db4e81200ad160b4e8120b3b056acec5820aa6a68a6c9ac91526892b166c3c13821c900b41aa05502b4774e474730b04e3a70437913d53a0b3e5721fb1414a091d18a7d4626ef0d902b41220aa,0x138b13d43644e015f13ad87c6e159b2899a9670427a8ef8158c3457228244fc3a314fa8c4dded4d056aca0fd86f20c9024c4f46cc0d02c8121429e] (by decide +kernel) hn hp trivial
def s42 : State := ⟨[221,242,231,169,204,203,190,165,229,248,261,278],0x8800004023000098a0cc1422fa033f1a9cf07aff4edffc67ee0f3ba0d3c0ba14d5c0a02869050420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p42 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s42.OK f) :=
  refuteChunk s42 [s41] [0x13591a75a74a3a15902ada76b2b0228109a9a6b269d28e94127f96a08240d98a3a37eacac4d00aa0c228e9a74b2b048b4cd660a311d530d0b548fa03f01f1a86d310bb8e947924ab0d50640154b300348f04dacaec0b31f6895819047c0e95a86d4127a9c90a361e4,0x169a0e745581aa36b0ab00f26fe1df3521426b361db0f24dfa4c71e08245a907f969d8f2477cd4151882a8dee3b53f8824c9609e7049acc166c6f70d53100972b301399b0d44ea1336b1bdcdee4ac0ae344da4eae4049b5204e66cf0c80ed94387f12ddb485a9a8e2,0x12730ac83287d13829399a743c22f72cace48d3a02c0e841221aa055acc079209068713ad6565ee69993ac7821941e13d08e0a5ee595a84ce4851b3794e214746fe50e0f094746f76a682a89ea72447c13d43640931d29bf453a18b049824c74a07903b8a7876a6f7,0x1382139876c8f72f7284ce484d76a42cd9474d3a02c02447749e82560641a821aa055b4e92121921d1284c99c0930480b0477472428da8e9a90a1c1e11c74bdc3c205628e9a90a1c1e134e89c02c115634e81220ad0562c814746f71d089cc1221aa0558ae10144eb,0x2d480bb8244dfc0ac50997b87747246a405dc1226fe160a84c9ae0ab0c61c109cc1920550228324d480d502454746f70d505c415470459b0ee87743ba1609c103183c90c905902b808c] (by decide +kernel) hn hp ⟨p41 hn hp,trivial⟩
def s43 : State := ⟨[212,242,231,169,204,203,190,165,229,248,261,278],0x8800004023010018a0cc5402fa13351a9ce47aff4cffed67fe055ba1db40be14d5c0c02869050420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p43 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s43.OK f) :=
  refuteChunk s43 [s40] [0x11590ed0ff23b815906403187f91dc06300fc7ec3538a318807244051770fd84ba25301d8ff25dc0569fe4fd83a439228291de7ec25d02b43185dc3f60630768c401d21c90a3691547d0ae0e107e947d0ae0e1051b594017cfe251b1dc064188018c3922d01a824ea,0x159f2898e481a839206983406f249386481146e415c1c203501a80d320285367da1e11c2034070837202445643b83921fb0d762910c996ec772927402097c95625f25586316663b837d2ccc5703b947c12b10082b825f8ed0e2c2b837d02a85643b46000e50956b3e,0x10d82c743183b903b285076a091513146c1040ad26bb074e483c24051bc815a1b203eacf86f04c93ed282410c08438406b8784a262de06c8e4870803f06c835c3c23ed1c20364089513146d4263c23841bc81221a82ee06a00d20ac1e1135c99ac1d0bc8f0850c07d,0x103ea84c9ae3c20d4069899c3c26209f9099c1b20488ee45708040d80ee4120b334939ab836019958aa0103604ce4860ee4360a2625c1c152184ce0d80f08b783b92ee06c87720911d20e40dee7ec15c06c87844ce2670e940f41b27a8024567cd3259f0ee524e927,0x67102ac58d06c077209114f06c00fc7050d93100b6c1b23d49339620a0a] (by decide +kernel) hn hp ⟨p40 hn hp,trivial⟩
def s44 : State := ⟨[221,250,231,169,204,203,190,165,229,248,261,278],0x8800004023000098a0c05423ba00bfbb8cd27eef4e5fffe7ef0f3ba093d0ba10d5c0a02868050520201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p44 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s44.OK f) :=
  refuteChunk s44 [] [0x11e4acd8e482c16140e74fba284374351c2e202f03834ccfba6e82688ed4582d4d056b52c1083c9370acad2148bf140392921405614f2cccd94a133921424544b25370acecbd0b28509ac94dc22c11dd2ced6765e81608ee81580aa6a3824015a2c127fb5349f41e4,0x1509865566c0901609c156402b81e10ee984cd3b59f351c582b280ca824053605705602acdb4b30048acf9c94b3e4052cc04e609159f0f0876c4e005697b9a8e4ff6a693e9a9a71d469accc30c07a6a38a78de46f20c91bc91a6d472701ba0bd00ad056b104dd04e0,0x17a7a44966c5131e10af89c07052501b3ca264a01d28b04126d47048a8e8e08a3a3922ccc0eed48056824d2368f73921c10dfa6f259f01dda9071d14d82b499209347b9c90e086fd379144da8e5ee59b124c1540911dd352012280a1609c147740aa5099bbc5827e9,0x159b3520e0a1941db28e8e0a90a0ca1c9032a0620499c14e483a50489c10946f401da86a9a4aa1c3829bac76a2ac2701c10dde91259b0e443506e8267024d834a303921c1474a091382128ce0a3b50d51c10354aef156024ce0a2ac0d51c91a903a551816f98686eb,0x11e4acf8dd63b556f9b3011619948086544f6b3b1e4b9312363c204734ec74a90a382b520e086ef599a3e0e0b04e37b822ce0a704377b100e48513509a3f16506e12f4284d1f8b283708b050140ac59d82a9676d3b392144c784e4c71f13fda9a4fa7252cf9014c40,0x148db448ba849e4063494dc808f1e0b9312364ce1e128c51f03a5156350d868c400453494dded146202ca011905e59024294627245098655a82804479aced202b151e49380deed124060ed5a526d740606652026b70391751426d122672010dd8d4159da84d202e3e,0x2b3e71820309921883762404dc44e0] (by decide +kernel) hn hp trivial
def s45 : State := ⟨[250,231,169,204,203,190,165,229,248,261,278],0x8800004023000098a0c05403ba0035bb8cd27eef4c5ffd67e4051ba08350ba10d5c0802868050520201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p45 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s45.OK f) :=
  refuteChunk s45 [s44] [0x10ca8244b804ce1c412f8968b3e59a93585822ac0480f0877ca3a59f1bbc99c7053821bbc7844d658e9bf54601b25998f08582b3659f1c149ac3be3ed1bf567c4c70558ee8bdc4d65999c7567c14b2671c114603c26a3a8e8158b281e117b965671d37903403c80cd,0x138206c987c4ea15602409ac2be5a02cf966af4a3d681f964007e3821c1166a0aa60e3928154b202750f0877c3a10caac40deeb201da935878471d1608ee584cb3359b2cac158b3616086c81a4b361df2cac1540d01da8ab0122d4704993383546e81e11358742199,0x10ca824ca127e215c02b4a124e559b1bbda9a6e137093a89fe09103bb4518604e50552cac5707ea6850f047742b80ca823d64a0aa35e127811e19569d2cadc986e12750af815ad3e2f402b4122d4727fb5349ea1e458a9ba076ac3e37bb51c154b1071f2c8166ab36,0x11dd17a00eeb2847e1c156760aa6a6834966c51d268834857c0aa04839309fe4f53779bbc9d4d3e03bacd8a124e52f4201185039f14f8655a7617103f06541265093779b28a1208a2541215666b2b284acd9666a130568a7815a3bc056822830e0ad03e92b015ab3e,0x338837e93a8a3a6fd2750349a4a8021e0acac71a3c12751b187925a513012a0d86a090550ae02c6171401349857c0aa71e9b0da323ad0ca93947920aa509b8f80f82ac5959c145703c15958655a74a1303bacada744a859d82a9a9ac26] (by decide +kernel) hn hp ⟨p44 hn hp,trivial⟩
def s46 : State := ⟨[206,231,169,204,203,190,165,229,248,261,278],0x8800004023400018a0d01402be00351a8dd0feaf4c4fef27e405bbe09340ba10d5d0802868040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p46 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s46.OK f) :=
  refuteChunk s46 [s24,s25] [0x10ca8e9499c2ac7a128294068d9360974dc5e7040d50654122b3659597203247041df1bac314c404012ccc582d4d1df01e83186eb4010b04e082be2ea06305706f259f10503d80ad599a0085821e65999c10dd66fd5160b041a019203d1fe967c5cd05682b0e3a51d,0x140a1f8872207e37e946e2c28d05999fc88281e6268acf89a251b59f10510381ec16082a91c46c103bacf89984cc0c901f8ba8b3e4f601f80f24a71da81dd67cc402670798828b331da933053e19928dacf8e084140f60ef8a362ac0f61c1167c4cc1da933033205d,0x140e2c805580841e49fa4ba6a3160f0231e9eb15518c12d426b202e98240e1081c4050648792b4082723e1c787c6143ac94792b4025e8e21a981883823101a98b3e37228c499cd4c4061750dd65d471834c94624ce40e1bb0558d3f4161c1077c724284833e713388,0x15188621a86199045a3e11f86e43661338112b3e6a18664116a314061751a98b400478f25462c3469f9c10558c405a0133034c7041db207076c2ac518946c3cc50905682b07921881e4868876c7240d10ef876c51b0f31424e100aa40e2c80fc208437eb0cdc402ac,0x10568798a360aa0c90ed8970b351e086641042ac518ad00e081883e71bac99208968d0a6c0e24c90483530e083be28db1020bc6ec5901f39c78b4071eb49587cd4c] (by decide +kernel) hn hp ⟨p24 hn hp,p25 hn hp,trivial⟩
def s47 : State := ⟨[222,231,169,204,203,190,165,229,248,261,278],0x8800004023000058a0c01412ba00bd1a8cc47bbf4c0fec67f4059ba0c340ba10d5c0903868040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p47 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s47.OK f) :=
  refuteChunk s47 [s35,s27,s26,s32,s34,s33] [0x103a285053ca1325fa3983045aa59a96d83002a214c06000fa8e613281d1a84b053df284d66ab1a03ea84cd9ac270b338b20a03b514f34b476a29e03e9eb80e2d4703ea3bd1cc70435d024d426b35477c1405307be59ac138b543b5160a3bce083c22f71c9271051b,0x1035b51cbb85c825f824cdfa4e05a02d010284bf37e8a7c15ad4d0564e24784af42558ee51f04ea48520b147491b6968a7da7491b69001cc0e2d3a48d8b04e0880a69d05e44fe7dd1daa8500e228c59a8a88d98a3114f9311e84b051513d65a663b948539316202a2,0x103b1b89a4ef426a39759c645d616082b5620afa2700a7c52cd3340a24005823ad13406545820766a38ae1a7481440513800e27e96869b6cb900766a3a870532b404818ae1a1a7e903b01c54740ad595346987e4e037ea0512121800be2c4050c6da0498e9453e071,0x147c2070dd65d40cca4051f081c3761338e083c269901e92369002ee350478291b47b97709a43c904981e858291b480246d1c68dd1e48b049a48f70498b04e084d21e128e8b905c83740b0476a17a5882850b9091b406062057c07114f8a6415a4e015f1fa944c07e,0x338d9c64e2e7140aa38202114386ec14ca0311f0a3a6a381f9c7a0721481750dd24ce6a3acd49c029e0d52071a8619947c1b582f41990449721c98d32] (by decide +kernel) hn hp ⟨p35 hn hp,p27 hn hp,p26 hn hp,p32 hn hp,p34 hn hp,p33 hn hp,trivial⟩
def s48 : State := ⟨[194,231,169,204,203,190,165,229,248,261,278],0x8800004423000019a0c01442ba00351b8cc07abf4caffc27e1071ba083e0bb11d5c0806868040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p48 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s48.OK f) :=
  refuteChunk s48 [s23] [0x11dca028dd25d326b2028b9a0ad056202832880a28d82401204bd513064897a07e26b344853ca2625e81f80c0705382146c9ac2a257fabb519851b14f01f968007e151121d474a266a3817c0b8b051513d645180680a5a850faa6e828d93307723c238e83367100d2,0x11e1024c7726fd61339316202a26862850faa6e81e127fce0a3b9055284da66d26367824cff26c326ba42815480a28d93a94386fe51d02414383b9505146c1266fe68d2cd47844ea3f081f494c28603b3504a362b848d8f09a4e90927502b52122b81e10ae12365cd,0x137f0a5c0f891b489352c0fa7f9480a0285704ce699062030007648d81f564c80a25fb4fc2f87f124fb49d2026fe28db8c03003c96a68ac9a684d23fca0287509013fc8ae015a0aa48524252142a22671bf52144ce056a828dfcd1a59a9ba07843c2049a38cb76909,0x139213a88107040561c90dfa4ff0f4034144ca26513023c55808f1590ed8154d4d27f93d419ea3a0481c15a9607c382a87144ca3a0482429474090513146ce0a0ad69f9bbc0f8d4b51d0f09474a2615628e878418d1e10ee436007e2ea0ed94746ef4852028a36901,0x4d9809003e0a89868d0c595ad011de3b968b9bf894e2a2518ad01474b2b3660f096567051e102a85708e327313487820aa37e8790e483c2] (by decide +kernel) hn hp ⟨p23 hn hp,trivial⟩
def s49 : State := ⟨[171,223,207,233,169,204,203,190,165,229,248,261,278],0x8a00004023a00038a8c8142ab2823e18c9cabeadd71fae27f4bfbba5c3f39a1dddc88a2a62440620211010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p49 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s49.OK f) :=
  refuteChunk s49 [] [0x150423649741e80f414207843be03e8a7c96a3be3778f081222a947e0244a100906a6865453e4b51df1bbc78409115602451f807e03e972032880a3fd172032807e03ebd540b84b52e52c7564c5ca7a88170a101e43758f08582d202520e5410c07d4050f085880ad,0x157fa3f01048fc47181f89523a958523f03246e436b16f872029f0d5142053e9ec0489b589745be36b1011e941aa2840e403d038c1d493245581a83f092e87321a803f12907428fc3758ab1a4639d0d301f81200930b886500fc8fc40e146d1b24c940e2050a36d4d,0x10d5132477c17b58e9e6cdde5a347e12907841751d9202900439968d9b58a1007313f8f081226bb25235057ee29b35a0f081208fc0ba9f442ea0913720ef85fc81c0d50e642ea09140e12687526d61df06a9eb25cd0d41b4cfd81942648218ba68fc048a38cb4a391,0x932435081c03b86489921aa264925053e19203b8a7ca106c3] (by decide +kernel) hn hp trivial
def s50 : State := ⟨[146,271,207,233,169,204,203,190,165,229,248,261,278],0x400108803204023600c9889cb3422f222341dd8debaadcf9dbc26a91f3ba1c3429a9bddc8802262072420289810100080204000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p50 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s50.OK f) :=
  refuteChunk s50 [] [0x10ccacf96603be27781f80f4d4b36b1bdda7c07e03b9b59a9619547182b5a4e0ac2670e3077c27e0caac514280797a14591a966fe69f06a89def3a479b469a7c6f70c8b52c0fc80a59f02b4158d4d1d6b4800fcb334051311a8cd3328d8bf9a7c7052778ef8e3a0d2,0x11db1b5815a50869c8ed85fcb3e6088e0c1268f3056b535a3e3b66a5a3cc15a0ac614a028dac0ad1db1720754d2d17f2cf876a1996960e200baa1469f06a9e72b3e592934877c49703f01e9a96d3e59f02b5a4e0aa27797000fcb1403f3d0a2c80796a59bf9a7c07e,0x11df07983c80ad264824d66a3be03ca8849ded1f377b4c51e618d1dc82b5a9a0aa0f213bc58851b17f1284706177277a029a5a4c91d8b4e43c851b1da93bc78471d58a0ef8d7807e58a06a986a191693acf94422fe27c82adc42d4d26701ec0fc3aa277972099c0ad,0x103f01e85246e91e134e8d9e0ad0558dec2f6d4d69d34e497e07a69d34e4a363c238eb52c3ccb3e699bd28dfcd4b05592d0364d4b0558ee43c8b3e28d8f08e3a3b569c8ee49de3c23ed1bdcd9e05003f1f6893cd2704993bc7726f659f0f08d641aa37b350dc986f6,0x128d81f9a9a4cd05581e878471d59f1bac828d3559f0b0415a37f59f01cd67c41420234b453c2c11c1971c15a0aa6a59bdc95071d5980a785363c26a682a878471d71e8655c5e6eb79d0ee853629235c0a785250516a681f5a723c217f352cdac51b20a30d4784d1f,0x10319fc967c3b14799c14a36e3d3f90eb5a4007e6a12cccdd23a214f9310332d4628d8f0815a3b603f02b40eed4d2842028e3a5a26133d641583c259f34b45820ac4712ccc15a6f640101f91e60ad2620dfc76c1950568e9815a19903f01f5a9a51b27c9ee45160ad,0x2b141e101f91e68e60c4b50967cd2d03f12fc0c63c2] (by decide +kernel) hn hp trivial
def s51 : State := ⟨[275,207,233,169,204,203,190,165,229,248,261,278],0x8a200041232c80188ae81462b2023598c8dabaadcffdac26a097bba0c3429a19fdc8802262040420209090000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p51 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s51.OK f) :=
  refuteChunk s51 [] [0x10c8acf967c3b528434e5a344c903d30696540aa16205780fc07a6a1acf877c3be6a182a8a1071d1dc8e205444ce0d52cf877c3b659f1fc899c0931d52bfcf9229304981f80f66d60569c74dde3ad37914201582fe3840bf815a4ea4050648a103c215f1358e100d2,0x10552ca877c7e25998ee47441aa14f0ed45820aa8b22c680c06bc2e006a89722c105501f80f40797a834c40fcb3e1df02a8dec3b905602b0de43be4799bd815a07e3ed06a8dd6d4d05681e4a104ef05602a8354c4026702a815819962034a40fca0d05502b1a52199,0x13f91bd87847084053d410141941e10650818b330568ee51e607d375942078471d380b91c0fa3c216202b49de2fe26b17887645ee17f23f1a4e199055202877c6f65999bd8354b3b50b82a80fc2a25052ca9e841aa79d238c76207e50b82a9a9a5d30c886a877c191,0x159813bc97a3b605538ac0eed1b264acc09de6f650501e51e6d360d51c2015429d0480f0877c4ef2648ee41264d11e10b04decd4d0f313bc3c80aa1dc93bc77cb3e47e28285440796a1879077271d3843534dec7081df0790decd4d28402b501408203f17b8784b3e,0x28e31da824c1540790d502b0fc84c9] (by decide +kernel) hn hp trivial
def s52 : State := ⟨[271,207,233,169,204,203,190,165,229,248,261,278],0x8802204023200c9888ca3422f222341dc8debaadcf9dac26a81f3ba0c3429a93ddc8802262040420281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p52 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s52.OK f) :=
  refuteChunk s52 [s50] [0x11e1174c2fe7da25c07914582c40bd8f083283c20ca10503d0d4d0c80ef9a960ad38e946da58093510b5341260ad1df0ed811c51b69caccda581920690bf81a40d227c82b49682c10f213e48084f93748b0415a0ab27c83449f2079160b4e49f20d238e9c589de708,0x11e10ef8126d3e055946c1223c20f2123058871d26b1bc83cca2168d2cf90141aa2e0352da580ab59f0ef89680450680ab01182a36a5a051c96b33056b4b034c0d06a582b4122d4b266905077c0931df02acd9e1e668d2cf9014d27049acf877c0d038b1345a7c29b,0x126b202810c3c206812f4b8e9eb1ca85d49182fe0f2034897a3b126b0ab010538837bb52c808afa160b49d67c80a28d8791a96f4224792001562fe2668b05a1cd2d59f024c35c6cf04982ad67cd120559b3da74d2738e90103c851b1e11b883286b21e1023da968e8,0x12750bf83602a2069065476a3b91dcb508dfc6de51d0ab01a44ea0f203489f20ad26b12f476a3be15492f49ac4d61df06645401990cab5350143c248a9f8477c2ac26b01f4bdc3c21d68aa5a2e4bd1e123a8dee4040692c5093619515612f431a4d626b1771038814] (by decide +kernel) hn hp ⟨p50 hn hp,trivial⟩
def s53 : State := ⟨[223,207,233,169,204,203,190,165,229,248,261,278],0x880000402320003888c8142ab2023618c9cabeadd71fac26f497bba1c3629a11ddc8882a62040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p53 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s53.OK f) :=
  refuteChunk s53 [s49] [0x115193349684f90f61420a1041437593e43c84a128410102c716403e81e9a9a9e60f305f05fc4f969a1f849a42c10f213e567c8140f30bf89f2d4d04593e51c6d411c48bf83ccd0c8b21280b6a1991d207985fc4f940502096666b8471accc0fa7e116082b41584ef,0x10d50195a686ef160824d67c3be24f01dd1c65c840534680fc0774052cf94424c705507b097029f6a106a08f629d72506a1a3651b1da933077c6d771e133987c6e82660a7c76a4d10550b1077cb3e59a946da841865a013260bc4cc1df02a83cc2fe9c402a83c8404,0x11da8f089ac51b2688ed45880aa0f410103c8b3e1da86551b48fc5953518dd0b351daacf966a3b524f1721a8c51b5a01fb09983be0552cf876cb3e7a130a02c407958a2850ba83883742ccc2c91656142cf9e846bc2670ed493ca1459f2cf8b80b2a58d0ea4fd84cc,0x2d2d59f0654deed391da8f089acd395850ed55fe4ce03db4d4a362fe1e11358154d4603f1bdc77c6cf1da93589600931da8ef85820aa6a301f8dee51b] (by decide +kernel) hn hp ⟨p49 hn hp,trivial⟩
def s54 : State := ⟨[87,181,222,223,233,169,204,203,190,165,229,248,261,278],0x2000000008000002000088088840a30020788ac8143ab222be1ac1ccbfbddf2face6f7179bf9c3e8ba18f7c09c3a62041420201010000000000220⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p54 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s54.OK f) :=
  refuteChunk s54 [] [0x172512982eeb101e124005820cd1e4bd0894c3c226224003644d7049acd41228041e0a4009464d7042175031c08404801f0dd23c103e0ae011219540e06c960cd1f480bcec1146eb60f0f045583c114b9b206924a3032a829a726ef0472400b8409015c35307843b5,0x11de13394245d42519af010829f251b928a360cd6999b84e0a1b26a6abe4dd237b1bb8114fa06bc358133544e6e20d801615daafa1609ba5a864ce45981c8d303c9143124850cf59693b448126aed2542be8d86e3c2ea0a7c12651b2620f2450c28602f86c01266c3,0x103f34cca364b80d506c01264b80d81ba019a09303ead000fc2be048824503880c0bfa3f0dc23be0482d01214a3a6a68b043602997ac9b0d44e0cd382935c784f590448f2499c2b826b8f090383b42e11b841084d715f1310da26c21cfa89d2183bc14f8f25a58f3b,0x97347842c10c88a382f618d03e974c0f26e93742d0053e5ab58d2c403604b8374024c99a0936a186a80ee093] (by decide +kernel) hn hp trivial
def s55 : State := ⟨[137,181,222,223,233,169,204,203,190,165,229,248,261,278],0x80000008a008040a300207a8ac83c3ab222bebac1c4bfbddf2face6f7179bbdc3e2ba18f7c0bc3a62249420e01018220004002000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p55 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s55.OK f) :=
  refuteChunk s55 [] [0x1406146c3606da1e48b043642c136d05ec9880901e106b85703470bd93100e22c182ba4287823b53e081ac524d191e08ed523829e1400ed523817614c8334304d3403581c90186e91e124287823b525c0eb43046e91c805d8f9c3b03650f087823b548e2428d86e4b,0x16a686c1a826ef5828f08d862c125c12a03646e113e8618d6e6eb35393391f880279b81c85703b559505c5e6e07215c0ed451e2803619f84570d4636530f4d2c07769ca38c122d4d3778a7c4be07204897b899c3b537491ec0ee1b00668ed499c2805998244dde6da,0x16a08a7c35429f46d1a584f40774718b04fd86e437081dc360d4d066a32cdc25b63660a640e491c693824cb843c24852d0012690a4063518a361b068c965581ad4d3778a0164a0cd] (by decide +kernel) hn hp trivial
def s56 : State := ⟨[174,191,222,223,233,169,204,203,190,165,229,248,261,278],0x88400060231000788cc0163ab212bf58c1e4bfbdd72fbde6f537ffa9d3f2bb18d5e2983b72048420601010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p56 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s56.OK f) :=
  refuteChunk s56 [] [0x15131ba474451b2670ed41263be047b4992388fc25d1250d6aa3a51d1af123882c51d2031202e3c1daa0b0a36d2668ca84d4124ce1da9c15238c310c69ba474cd260498ed5c7a29f582b44c0e6d3550a284da4c8026898634dd23a6693024c76a91c485146cbdc0cd,0x14061759a5817804993382f46e936d85e9654d472d5060876a0931df3499e8482c48e2429a66b2851d2ca942809014f8a65a745ee6a6b4cd650a3a2542899c5cd2c689ad0143880468e0191438804416146da8e900374b50d1c705e374a850dd239a1df2850a3608f,0x16948a3947480c2eb1ba58626c5146863476b04e0bc024c1260610bc4178dd31653748ed47843b5618b51831af4261892b03043b50498f09a4c82c1df238c99cc0f1db1ba476c0721cb0a7de8428e032343d42681c2db20b076a09351d34a451ca3a] (by decide +kernel) hn hp trivial
def s57 : State := ⟨[171,222,223,233,169,204,203,190,165,229,248,261,278],0x8a00004023800078a8c0143ab282be18c1c4bfbdd72faee7f41f9ba5c3e19a1cd5c19a3a62440620211010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p57 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s57.OK f) :=
  refuteChunk s57 [] [0x104881f50144a60d4284c7842be28db530a100ac6a601f896a4801d48e403143c25040245e9ca3a6a620505586e80ca86360bc3a62468ea433207e156205053ed3a1d4b5300fc1aa6a6b53053a18a40a1421a9a07c3778a58a36d4c377946cd8607740202b05880cd,0x104897b8a366eb4800b04752d4c46e0ed8a364bf377b4649884a724981dcba851b1db34fd014a272841b90f9c15b47e1bacfc20916a60ea40fcd4c1d4a82875c18a58e8ed8fb208a156284d0141920c51bada9807c69692fcdd65cd3f4946d44c091056a0501582c4,0x11e1177096080a3778f0897e07116081ad0184d22840ea875218e1548ea4ba8b331db34fc0fc2ac58ea84c3406eb2d89bbcdd6a09375975015a2c457801f81263b61d52cf811481c40a2cf8112091375b48053e3b61d32850bdc0ad2581708bdc2c10bb82443501a0,0x103b12e87526ef3720e403544a540a0a5c7526eb2ea0f08fd26eb2ea062815a2c44062851e844931db06203046e41c806a89683c23dc06a80fc4bf6a3a050dd65d47a116a894e177049b509a8407669301cc0e2a141d124009720935050f08bac0ad6a61bbcba807e,0x226803f01d892a3aa1d49b583145b1] (by decide +kernel) hn hp trivial
def s58 : State := ⟨[191,222,223,233,169,204,203,190,165,229,248,261,278],0x880000602300007888c0163ab202be18c1e4bfbdd72fbce6f537bfa9c3e2ba18d5c2983b62040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p58 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s58.OK f) :=
  refuteChunk s58 [s56] [0x13649af105881414fb93812051b485346476aa27066ac411e6f460ca9ba5a5ad2c58eb0c5238d470c681f499c6de6960ea8dd2a1c48e2ccc19b04b030ad00dbc08b25e85f00c829136f022c0c881c69c9b78a368f32ea1b8a0a26de045a47097a9011dab5367100ad,0x12ea12f4b6217a4020191426d263749b583548e35098ed41226e94719b9053305148e24291c6aff03982451c66e414cc14521451b69c8240784f4a5833505a2891c602929c0c8f4a47c4144120d191dab46476aa13066b51d474f593648e74f9c3c23828a65238070,0x1374aca92387e26902401a9a0934803534126f4259f2400d860936a33d08dd251b50a1ba4da80642de024d1c6d2648e351c1220cd0550f0876a3a1693351c5581950bdb4b51b2a147258f080cad2640e284deaa4b81e10ed5a4c91c485353076cb3348e23f11e6195,0x4da8076689b44c4d00766898a64fb504b04981ce09609303981c40d66e96930e69238f424850e3c1266e969981905320766a3a40102817c14c81ada3206b37481f84d029f4778ea94282b836b8ae102809369b344c126d36] (by decide +kernel) hn hp ⟨p56 hn hp,trivial⟩
def s59 : State := ⟨[214,249,223,233,169,204,203,190,165,229,248,261,278],0x880000402300403a88c01c2af2163e3ac9d4fffdd75faea6fd179ba1c3e0da10ddd0982a62060620201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p59 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s59.OK f) :=
  refuteChunk s59 [] [0x103b8eb411e08f03bbce920008a0551ef412629903b28e85700930398ed41203be056a3dcdd23b21608eb54303be253024c0eea3a0d51fb0dac6c103b8ed453a29159320318805180488f0497429f2e81bc857c38804981f94606c11e086a18803be27581f09f251b,0x115c02a815ad4c0561b78122b2a28423e80e23b50482cf96663b551d0a7ce0ad4c2ea01f86e67e90c90698dbc08f1560d6c2b615736b8245a7e07e0d0412d4266eb04881f1a985084719b0c300a266a614205884f928c135854007a5098b0476a6f2289a3404fe3ad,0x11df415cb6a80c59996d60aed4d14c82a80f84c91db2ccc76a2820d506c944c4c9717a3dc76a70503e13e4a2680c37481dc154b33056a38c9fe5be36f24040ee4e52f7139452282c509a38cdd01a6272b5054268e327f97b89f23b551d34a5ea26de69b066415a077,0x1379203076a5c8374146076a28b0430a09ea207b599971c3543b51df01a07545183611fa4d840861d681ecfe24b828c0a2c98e3ad14fa85c154b2a1df203057017b0551b2076a51836d89fc3544b803ba0301262990551c1476aa3a59a86a8b8f05714ca3cc992a26,0x17a128e8d940ad03d93e49fe4bd58a1b58332090479b53432a07e47e01f0d903be35d05cc97a0633758e940f8b2a05694200f64c951302b54744ea055933053e3c140520510381920c839180fc192056accdc703a414f81f9a985080d413303241920c802b49f23c1,0x24c703f12e1a826d636406a03240911da9bdcdd0d271da9bdc75229b5952bf96546e22ea0e400c88e357f01f80f4c3e4718ed54131651c62cfa0bd1653758ef94747f1377931c582093056a85dc7009140a01dd1c609334f92e165009082b8a65a9a8f3] (by decide +kernel) hn hp trivial
def s60 : State := ⟨[240,223,233,169,204,203,190,165,229,248,261,278],0x880000402300003888d8942ab6063618cbc8beadd64face6f4179ba1c3609a10d5c0882a66040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p60 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s60.OK f) :=
  refuteChunk s60 [] [0x12df0f04dc81b215c1bdda8c80c2672c3cb7c3b61da8ab0350d468258210b8429d480203057008f156237011e08a6a192c01124d20478a74570e480451fa4bb83c23fd129c0f44b52020228fd83c247181d8fc23a469c8a7cba84ce0c41fa40f86f71e4a89ca1051d,0x11622fe0d944040452c19004d322ee0b101580aa2750e7c10880c03e16c436429d26486543643a3156249cfe280c37b9b2076c3b504806c00ea3c90d90ed457c8ee15c203099c0911df06c00ea6f715f3519a72d1f2d89bdc99c80c25aa38c79229e0482030d785c2,0x16890ab1414d4c82596f851c7ec2d889ec31ab0a57d97509743941d4a071028a0a3f4932580a4ba2e9ac2944e3a90d31bac77cc052cf0d88d824b01d485f07185d459f353076c6e40d3284da983c21620f085880ac4803040d7029f71f17712004d214f862880891c,0x14773519e84d2d2648ea4d8a4a724309d4da2b100321b5cb5a29303981c40da8f72c5c585e843a915c0ee015417725d0ae12390511d48239a7248c1d49ba5680d4d05694208080ad277901019a2930c51b78992f572428e74fe207c4800240b9b05b4ffa4000f86eb,0x10498244770d461d69aed68080c6a32ca94285e86a682b4a104f527513fc1266e92f435349de0ad27a879019aa270ca9b0c532093595351d05882c374aca98620766a397b89fe0ad5139b0c3543a147181dde762990ca93fc9de0cd2022c7474229b03996b42ef161,0x1374b5349f20aa2021b2055806437486a967cd4d8b2b51967c91c1d52cf8e0ad4d50a28e81551651340eb5018d4037493bc19a51350a06c0d9829f2779ba412705e2db12785883c205524000e6d293e41325e84a140228a651acd291d689ccdaeb100388a65654d46,0x476a3be0668eb85880cd056079142829f374acf851c299] (by decide +kernel) hn hp trivial
def s61 : State := ⟨[222,223,233,169,204,203,190,165,229,248,261,278],0x880000402300007888c0143ab202be18c1c4bfbdd72face6f4179ba1c3609a10d5c0983a62040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p61 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s61.OK f) :=
  refuteChunk s61 [s57,s54,s55,s58] [0x11da8654d9a2912690ed831a8e336a3535a3e6d113db53019a51b14b12e00fc07c2581ba4bdc0643748334a364bf0489ba58605ab6a6b8f02ce4bf68c9740dd24b025335354748e33650f2411e4b00421c1497e2c148a92c01263be0d91fc432ae3d9c4a84e7104f9,0x1374b8f8114c3d066b53499cd195930600b6c80469c8f2496ad3915c1ba4b5448f28d8f24d94bf92670244fe219540506350144ce3f4b530fd24b803f01f4fe23c11da81f4fe26e95181f90ba818003ba0b0db6d4c69cb4b10146bb0be0a641162b85181f910143c1,0x11590ef873eb255132400dc239f382946c7362c11388ac836419551301f11c629d5998ab053a1b20d4392c53a4ba04486c874680c28dac98e0a0cd9c5353564cd1f03f01f60ae3a14689770bb807779fa011a72d460451fc5a323b540e2010dd2b350499f4499c091,0xce2c78407e0d50e8cd741aa03f351c3441aa13e8ed4dde17f1608f084e20841e101f564a17b25f86a87486c10c3974c32ae4a13886890383a448006a80fcb2625c8a384fa07a03bc16da72b2648e1fb0354b1a03d861cba6d43] (by decide +kernel) hn hp ⟨p57 hn hp,p54 hn hp,p55 hn hp,p58 hn hp,trivial⟩
def s62 : State := ⟨[252,223,233,169,204,203,190,165,229,248,261,278],0x88000040230008b888c4153ab2023edac1c6ffadd66fece6f4179ba183749a10d5c0882a62044460201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p62 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s62.OK f) :=
  refuteChunk s62 [] [0x17120245038d4c51d284c5583c20ca1b0c122d47416139584c3c940e13a81542c40d10ed455882c36d068905829f2840e901204ea40a146c0ee6e4361b531a8ea3a27fad0105851b0caa89cdb429f51381c0dd651b36d1b0cdee3b5471bcec53219527f93bc19a404,0x159517211c67e2036b48120027957d12e11acd291d689cd018f4279b0eb5a6c0935881758dae8ea3660eb4d76b404062c40dd24ce14681da2c2d20618a38da8cc250ae1f01190c31690285093cb2a2f402b415a2c45950559a5a29f3ed024cbd00ad28413bc9ea1ec,0x15a0203077c06d59505d5c788d1038aca9c983a9049824015850869a9324784b2650a0eb47601b026201c14388f827793251b44ef46d2030dd209368796d9190d36406140c76a49e1620f08154d423f105cc928d4d6899324126d20264824c0e28e203881b4dd2093,0x8334a36d4646d16d8318d0f50930c5620d20479b4ccd763a9] (by decide +kernel) hn hp trivial
def s63 : State := ⟨[95,220,191,227,233,169,204,203,190,165,229,248,261,278],0x20000000080000020088000868a302011a88c29662b2a03cb9c0cefafdd6afffe6f3353fa8d75aba98d5c2c0e3e2040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p63 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s63.OK f) :=
  refuteChunk s63 [] [0x10caa4294289000bd85ec0ca3c235a933895629f6a30f080d6b1050024712140aa374824c1542991d53481a3848848e1c740d6d476a324713e029325806082f871d0d930c56546e93e312fc0c6d43500018477cf506898e5919e09369612fd2140ad7a10ee4e102fb,0x14850ac8558708045240499cd2c59f28508100ad1471fb0ba07ec030823c0c0d431d201854610516a5822c97ad0f4162828b6c5a041601910187ec15c0ac947428e0321fb05702ac710019146008b6a592f523890a0c581d03601775050f081540ab05505f0e3ac31,0x11dc022c7100605090a7c11c18c8b28ee55feb356a316d00ec06169b2c29004c316208ee815a7080d90ee05321b2056b481e8407d7a98f09a341b01bbacf9a5a0ad38e8a4da96390686ac29a8cd392671c21e8408a48e139810c1843663920364d4669c824cbdc1b2,0x12db1f1968091c47c139877c91c0569aec0c8b4048e2428e106e940602b5238b261d80e9070019568b2cf9214397038b50d84b161056926c15ad29038824da9690a1d8b8e40e239014f81c430809314981c9a6c0ad14c82b4e101770388a65a580936961b4415a5d0,0x18b08ee5614b2a6a58a88532b0a40106c1a960711d8824d862d4659502b4e10d461590a8815ad463f60ae05643c26a30ac94386e905682a96201b003b352d65471d7a1351899c708204247074a1824708a39a5208669f1ba453eb2a049822da1e5b64ed01860bc7c0,0x11dc4140d985a05092c154247c012f85dc50105182811f5214a3a3e00ea07742b825609960a208f825023968029b038b078dd2a14038b4d80e28e3036024c154b0a2d386562c23a9] (by decide +kernel) hn hp trivial
def s64 : State := ⟨[191,227,233,169,204,203,190,165,229,248,261,278],0x880000602300001a88c01622b2203c39c0ccbaadd6afbee6f3353fa8c35aba18d5c280a3e2040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p64 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s64.OK f) :=
  refuteChunk s64 [s63] [0x103212f52003be828a8c011e08b48e02a80f23b96962cf9e8407e61f1700a361b00d534b56546e93e312fc0c851b6a1a80077c71d48e1c21a9a2fb2668f09a8c8ee1d085d436471d38416b40e607e26701f876290a204034521407e48501f87622fb38e9c201560cd,0x11ce9c7415a4ce0258ee450a1b21d081f874207e59f1c7415af4238410205f73886a68ef980a4bd47e01f0120c3d28dacd40eeb3e36881f83601aa6a686c80eed1a1dca8291f86c803b8ee43321950551bad654c315951c7565471d28d9c21667057696ad01008086,0x147196b4928b3e60f01c5a962780259af072029f14d81c40da09338402aa2c22936a1b50c7523a113c8610b52d466a592a1a6cb0a40106c8e100ad1dc0a643640ad59f3094ae616f6a3024c7620aa69385bda8c09335801f80b0058049b519a1a4c90d91b5877c8be,0x13661fe91a26bb3f1024d17e09024f34b56800ad5950ac85440ad3f61740120d466850a291d47f26a309ed680a1c38eaca851a0ad1dc814015a04b3e01c751d43b9049b51899c2790d801d077204b03f06c073a18d38e9c75a4029f04981f5a74b2a056bd08e10408,0x229b038b079a6c071471824ce100aa69385bde84e4a049926c7523a16960a6da1a8e35953d09620d36585200836070835d8ea11a20901c4863160ed29] (by decide +kernel) hn hp ⟨p63 hn hp,trivial⟩
def s65 : State := ⟨[166,227,233,169,204,203,190,165,229,248,261,278],0xc80000403300001e88c01432b3203439c0ccbfadd6edece6f2173fb09b529a50d7c080a2ea041420a01050000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p65 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s65.OK f) :=
  refuteChunk s65 [] [0x10498ee900271d37b17085889013fc8f0874a2ac160a070784a1840a1c74a3680137b23c4fe251b0561bd83c890a3f882a8decb3e0552404ff22c10498ec429609341620702960934160f087742c10ca20701261774008b049ae2c148520041541e437b034819a2fb,0x10bd12c010807e05506118504a8361b0f0d9838814c82b01260aa40602183083a435e002871006014c93241542b86a6a838a106f637b200415851b2840335430814055135c58851b2842050a36508068902019a4081622404e2c7f926b8ac81582be0bb8f087842c1,0xa3687080607a50ec58626e904306310184ac14ca3687100aa] (by decide +kernel) hn hp trivial
def s66 : State := ⟨[217,143,251,233,169,204,203,190,165,229,248,261,278],0x20000088080040a3000a3888c9162eba20b6bac1c2bfadcf8dada6aabd9ba08b7c9a12d7c2a22a63048ca0201230004802000100⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p66 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s66.OK f) :=
  refuteChunk s66 [] [0x10382bc453c1752751c04dde4ea0f20f089d40ad2d085cc94a48c15f1f749d49031e105cc1544cc1e112e0e026cf055928da72bf759402a876cc411db01c4faa2c11cb02b42ea7b35981ba02ead390d802a899a0ac03a02b1a6ab2805601d07846ef04982447469f5,0x103b8244b6c29f138824c77c2a20562ccc58217527785d4dd02fb27796f164ac3d4020190936b3b59824049de17f05585fc36049b144135da6a05e1c81b4c58217f0d8126c510b3358e824c0f83a40b192e47842be48e12305f64ea0ba9394dd00ad493946c5f64a7,0x159d9e6c0e829b03ebd08544c31374024c1226c103a280c7687ab0550bed608d418b231055e82c105605ec0fa3c23ea05ec15aaff2598f0857c0aa1df05ec0f305114913bc5f65c80d501de2c24ef16082b02f705114902b40fa39715f349564a8042de2cc0dd00aa,0x102e34fc3c851b62093a85f619482706500fc51b62093a85f6d41493bd50b4e4a01cd82b44ec0490afbcd9862d273778b0494ab284050b0415a07414f86a83540748b20e5c0fc3c216082b0dd04d705681f9ea0d161c810305f62fb0f2276853c5a41310bec3c81b0,0x117d81f8d9016d0c912b877c2a203c9b3c35017b26b931c7842990bd8af83280ad27282a90586e836987b0dd091528d9ba0dd01e649386c0dd02a22750bed1ac1a23841294e1105e2750a641542c40ca0b10a362fb2750b105320ad5998a880fc70848e1c20952e24,0x126601e43242990bb931e2c882c1cb9bbcdac4e5] (by decide +kernel) hn hp trivial
def s67 : State := ⟨[137,143,251,233,169,204,203,190,165,229,248,261,278],0x82000008a080060a300023a8ac9162eb20036bac1c0bfadcf8dada6ae1f9ba4837eba10dfc2a02a63049ca0e01230224806802100⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p67 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s67.OK f) :=
  refuteChunk s67 [] [0x12778b04d980cd14d9fc8d860935748f0853cd4635e01d4dd029e14db51da5ad140f20bed238d3568d8a648181e417d93d581aafa48534b45320726189f555fe2c113b86b81267f2361824d5d23c2056946c76429b3619ba03543c23779b3cd9e2a20498b05a4e091,0x161e8a8853218a4062030dc8f4117da0b09704e60550a8853e18a27582b4bdcc3538413309702a23720af90580d217da0b0d3280c3628a7c57c6c815f13ac9ea4d11dd0af85320ad59a82b10580d215f01d40e905113e86b815a3c20499b5880809337793bcd9e077,0x13721344b1e29925490101a46e1056c1745007f25a002b0532d351cf0af905905d58e8a884fa27a14c82b454418a15f2ccc6d629915f02b0dde6d63660a64e102be0c52bfcbdc4cc3720a8857c07779d82b0dc8b260c22cccdc86e41db13301586961460608b6206b,0x114c9344e106cc15106c015a51b03bb50568080c03a06b90185e81dd02b4154b334162b78d6a80c15f06b815a5ee15f01dcdc82a21df01d00ee6e440606105320aa4061b4c57c0ad15f05b40d26ef14ca0304dc6c8263b4485324c70b68a4c97017740e0a641a46ef,0x280c2f702b50387ec02e01645321a8475121da8251b0ca3464dae1942020348dde0d217d93a8fc81942661c2057cd2735e146c9d40d26a09c215d26bc6131af0a364ff3708630154487] (by decide +kernel) hn hp trivial
def s68 : State := ⟨[191,251,233,169,204,203,190,165,229,248,261,278],0x880000602300023888c1962eb2003eb8c1c0bfadcfafbda6a1359fa083eaba98dfc28023620484a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p68 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s68.OK f) :=
  refuteChunk s68 [] [0x137f1ba523880c5999b6ce103b917dbcec91c0ad04993245260aa02685f05f66fe4012ca96543be68f9b0c0ee3b915c1c2163a8021dc944c1222b81560ef982206425eb4652383b504782b547609336a02b4ba80ad1d505e8a360742ea0ea963a3b93840bec32a0d2,0x150a05e9ea67f23643d4da96d2d03a05e8d307f27a33cdd63a3a1269347d4267080d91f2097af461e10f08158a263e48534d76901384392cd768dd15c02b4f5629168c9aed4763b917d865547607c50985ec0e2513725b53076cb3317d9c201226fe2898ee5eb217a,0x11dc824c12280420602b49ea3b91dc82b412640838430951c66b835c024c0e65092758244f665bb0399348fe44140398ea476c0ad2899c208186eb51d92e47844cd056024c5585bb14d02b55e03aa58e9be9a8e2b8056824da4c07415c0ab02f8e407190ed87340ad,0x10d801d880804d28c09a04c429661285f09cc0ad1dd34c4da80ac05506a80ec2fb2020134a3026814b1af094e0ad0d50a584d03ba12cb4c4da80ac05506a80ecd356942ca87722b80d812f5a96059132857808e6bb27a8ee5ea67e258e8eea2c20ad038b52da84d46,0x11e141451f06e40472010d8ac414161b6d8820ad68c8ae10284a90458ae0558d1951d8ee419aa3b03e284d2382fb2648ed8dc85be151144c8090511dc823d64c0761dcad01018f5969882a96806e9480a0b0e1091c40628e815a3b917d93256661b236a05901544a6,0x2a3b37f34c8dae6eb] (by decide +kernel) hn hp trivial
def s69 : State := ⟨[183,251,233,169,204,203,190,165,229,248,261,278],0x8800204023000a3888c3162eb2083eb8c1c0bfadcfcfade6a2151be08fe89a92f7c0c822620584a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p69 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s69.OK f) :=
  refuteChunk s69 [] [0x126b82301088e340512a05882fb6200698a361ec40a13803243b80488ee05321921d812a05882b217d8348b323b582593bc32a2c10690ab05f61a60691f8942e6b204993e49de36f825c589a9657d61496c51c22c10690ac81a419027792ac12629903f01f5476a13,0x12d68e8c9662840c90e8c0f2f4f2599f2541a28c15638bd68091c28d93e49ded1b0d8024cb5a39f71e8ed54301a6151a3c45884d615183489ac192154a38c19a194277824c0f48c81d817207604f50c11be89c0192042102102851828490305f65dc47192aca30a3a,0x11d48ab1a4c05d04889b8b9a4e01621460a262fb272868811882c0d3146c3d84f92692050108e3d36696c4ba6f506209c209f23b827282445f60d21608791c7a2b237213bc582093275a0505f607a51d249c53e1ec159033458890a6898a30a3a4ef03ca85d42e6ab,0x106692e494a4e51562be8b9ab4048e146c9f24ef17d9b309de0932d68e7c73e29906686c0b5a39f0488bec19a7087258ed41228e30ca97a0b543b027293d51c6195272ad009ea80c46d17209ea40c2042050a305092060bec9f22c127597341264f92758ed49ac192,0x172585fc5f61a0] (by decide +kernel) hn hp trivial
def s70 : State := ⟨[159,251,233,169,204,203,190,165,229,248,261,278],0x20880000482300823888c11e2eb20036b8c1c2bfadcfadada6b4153ba8976aba90d7c08c226206a4a0681210010000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p70 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s70.OK f) :=
  refuteChunk s70 [] [0x104524709882830c10a7c1540722db41440a2d1f03bb499c7a3be37492e836007e0c6a4703643b65999338154b3348081e45321b036d81e47321aa0551339a580777a11c21476c350458f08e0ac35374a7d50186e948520b053e4c44fa92e87842b805683349f22fb,0x140e20313fe91c4060ae0558a3a0bd92e8dd2d271e10ef899c0aa71e81909741b025d0f09a4e6e90d80a7c7204b935a85b099cd1f59986342ee4ba36da4292140aa71e81f8360a142d892e835c3c236192980fcd0c26734b166618d7a11c21666a266932071018a3a,0x104713bcdec51b2779bd83cc0d22750f087742b81590b041564ef7a1124da84c295998f089d64d215906a819e6f61e1132435481c406392c9983c2374833cfc808c2778ab12184d22dd823052e4ba1df02b53fe3c226ba4309aea034fa974c15606327c8b04e100ad,0x9c2036018d58501c547480c1df132563e5d00551c200845aa1371c2164c6cc0569ba4570d4b27a8ec036018d0552070e104f5264a03010c80c27a90308080d215c3d0870840c05503345823c241603345822b205528388081ec] (by decide +kernel) hn hp trivial
def s71 : State := ⟨[191,222,259,233,169,204,203,190,165,229,248,261,278],0x880000602320005988cc1633b220bc58d2ecfbbdce8ffce6b1379fa0c3c2ba98d5ca9033620404a0a01010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p71 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s71.OK f) :=
  refuteChunk s71 [] [0x11dab4d47847c625830f476a4ba1da8e94126a3069001c8734d351daa8ec784d460498ed5474b1f1e10ae097ef421d3023c53e076374b91c744d391dab4d4784d461da92e876a3a9049a8c123890a69c8f08bc4a3b1d8ac14fe46e9473024c76a3c215c033415ad4d,0x10669bac1264ba59f0ed52147081e102387722ac7aa92fd2148ef1d501cc7843b938e9c20a362b8048933896a4a12d89695c9691c51d946d47619537f1bf83603b906697887843b61bb8a4897e2b851d946d238b1f1e10ae09884c43748e9811e8c06188a7c744d39,0x151da470bdc3a63f90f090043a61da8ae015a51b3df1c2076c3b56890ed47843a151d946cd5607e03c9bf97f24bf2d2022852491c28d8ee41580cd04981c40d8d4759f2470746071049a4280d8d3e3749c74e100cd0551ba476a2ac1bb824d4766eb25f824c3323c2,0x1374b4e81263b51e10ae019a0ad37d28ecfb82b803f02b5a8e0cd0c3351c52c0cd48e03347240ad7aa9ba494ca3b6a39310fd42921d48f09a8404a1e102b5a8c4c46a381f94767ea4808f08d483b959da8c01540cd0450208a36b3b51334ccdd23b52673d6415ae4b,0x10458e845187ea480a34019a05f4710ed499c3a11e11c21038d4603f1f44b54182726351899c3c2384146cd8691c51d946da964a615c0f0899c0cd36b0229238299039351d41491c28d93387842b851d9f44b541821e1238876a3a17a10ae1474d391e11788fd47d1,0xa470e3a70806682a85583b5] (by decide +kernel) hn hp trivial
def s72 : State := ⟨[228,259,233,169,204,203,190,165,229,248,261,278],0x880000402320001988cc1422fea0345cd2f8fbedcecdffa6a8151fa08341ba10d5c28062620404a0a01010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p72 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s72.OK f) :=
  refuteChunk s72 [] [0x159993bcdec2be1d91bd87643a27a813bc7849f51d935087067ea1e10b0566681139235347844d14050b04de40ad408a0449ae6c828d8f08bdc80a0ca0f08dec6fe0d92454d861aa2f728e8bdc5ee1e135090226ca0d528e8ddec1d0d00f09a8481128d94208180cf,0x12540ee8fd43731dd0b047843c21b98b053ea2c1277b9216668113922024a068010568650fc4d41400940c9408110568b050148040d530a415a4ef056940c582d4205513bcdec7051e106c89ae2b214f06a89ae1aa03b8b04126b0615f1bbcb842be4060f09a84811,0x137b13bd41cf40056a045e74a2c36b01b1238f4f40882b47846f603e8b0415a6f62f4140da9a51b37b140c9de7082f40f081203be25c0f08328508056b5050226e8159024cb9a4d725c86a96806e41cf9bd90183c26a120456664ef46d28b0dec8da1608f08dec6bc,0x151d8ea4126d464718a7d5f40934601fc8de44eb38e9c20a10d4d20a120857c1942500b0501448215f065101409369aa3f098e3a258501dd238f4f6a6931cbd0d4d1e1024077c4b81e10650a1105704812a5822f4f3fd05ec0ca4a037b13bda6ad4d056b505022503,0x16900a6da4e7c9253a301a404ce3791421014a3a0d92cf8e10d4215c13ad66a0932840b04f720932501c74a103a904993bc1262c105697703643c27a79bc89d6a270568b04de40ac4088f0855881137b0ae0bdc08f2f713ad83c0932501f4983c18450702b5a50093,0x28112f72cec1260901608ee944e2c1049a3b8582d3a2f702b4158716715accde840ad4009c745825ee51d9bc8a3640428d8af902251315902a8bb85d640a1460a128091609bc9a844c9] (by decide +kernel) hn hp trivial
def s73 : State := ⟨[252,259,233,169,204,203,190,165,229,248,261,278],0x880000402320089988cc1532b2203cded3cefbaddeedfce6a0151ba08354ba10d5c28022620444e0a01010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p73 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s73.OK f) :=
  refuteChunk s73 [] [0x10c692fc5642ac2670f085702b215c0ac8df408a1da93385702ac1e1066431a4c414d81d0dacd2851dbd0899c0916a33534a1040c4089bd8a361946a193343603c20550e4102280c2e42d001563c24049bd8a101e42de0f08dec508408946d02251b28407908180d2,0x16902c7e0a807303906b8784d2737913ac15aa3b2670245a8c9010cc86349886fa1dc97b9474f3703b348015af421e13d08564d4b4f10f0852ca122673ce852c71d2648a7d620f3714fb4800e208a5a001d8fe4b1005681d899c5c4588024c15a70827586b944e199,0x16920a5984a7f203b024c7740ad51d12a00ec7da0268a58e3ab102671c7415a7c926481c82c60ad03f2ca80ec18a3f941380fce2a2e22c401260ad38413ac35c2b215613acd98071513b8a964c1aa2670f09a8e5d038417b94764c91dc8ae1a502ac79d014452cd3e,0x13842031a7c496039b071190c1e3660ea4bacb050569c200fcf42723abbc112d461c00e0032a18d6a5a8ed474d4d28413e8b783c237b2c2562005102681d899cd2060f1c74154c1e4fd1c7415a3c204986a91dc0ad24f01d03546de2df1c75e844ce6901bc8e3a708,0x10389b320bc0931df35341545037aa024d83c3b16a5a7680da299690350d6208e33841f48f92b103e48eb4126f542501278fc4d43588238ce10f54468a050f708d15851fe892c04b24f34b56540ad6a1b078fc40ad049923832a04d03b352c762d420321f00088b2a,0x120620450186f66a686c0e105d62648a7d4743b569ab50c9925d04ed0ed4d9849e0498ef8bac4c914fa8e876ad356a19324ba0b07] (by decide +kernel) hn hp trivial
def s74 : State := ⟨[87,217,143,271,233,169,204,203,190,165,229,248,261,278],0x20008000080000220080880a284023080c18aaca3622fa22b43fc8debaadce9daca6aabd1be08b759a12d5c2aa2263040c20281a30804082008320⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p74 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s74.OK f) :=
  refuteChunk s74 [] [0x10381a74952708277a47186a0936a68244a3607e36b2885a9a07c27781f099818a039b4f8e4871d59f0e7c122d4b0bd9bd8b62f415fb81900fa2be0d50f0870e91c1d1935c15aa1c38b2070ba02be04806989c0a1c0c928e815ac3537b35358524cd275146c5f6d41,0x159f024c0e672437b02a89de81448e0790a361a01df1395a9a7086a6824c12229f2669ba07843a3049938053e1e414f86282ea2c103209d94421e427781f09ca1a803b9c909986d60ba86b80e23c20d32cd472e0ad38e9c91a9ad4d3921c74126d171cf865071e8e2,0x105513bc9de2fb59f301505851b1e10e6d86a91c3740e8c1263c24938afa09a6cf0c90161a2e6ac510bd049ae81c15f1bbc9ae3c21cb82b586a71d26b8b05a6a05c0ca024c3d00aa2778af83c807d0ca20703c82be37212ccdde090377935c78472437b3428faa4b4,0x4e3a0ad372024c35407e61a86980f807748e0e8d8524cd2e10ed9a624b437b024d67c0733921c903c807e38e90205f68040b781f986a4cd05593bc3440aa0f2146c9ae2c137b024d2141e4] (by decide +kernel) hn hp trivial
def s75 : State := ⟨[217,143,271,233,169,204,203,190,165,229,248,261,278],0x200080880a204023000c18a8ca3622fa22b43fc8debaadce9daca6aabd1ba08b749a12d5c2a22263040c20281a30004002008100⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p75 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s75.OK f) :=
  refuteChunk s75 [s74] [0x11608e5c126093039ab840e609302e0169a7c0aa17d93bc5884a548e02409ae3be3921bd8340190048b50542871637d0ed0d9439c0488e8c73e0912840f0812007d3790650df44ea02f939452469d056865073e50820606509986fa0bf8b100f80ad0488beda9a9f5,0x1206024cd824c7056824c78407b1cb93bcd580793d781f10384ef37b01f49de6f62778f08810093160b534dec3b63921bd8e4851b27781f40f84ef0d51bd92383be28d9bd8bc4e2837b1380360d4d17dce215c205c02c82a89d48f140e13a80ee4d70bd81f0e483c2,0x10d8024c0f83a32688651a245c0585249c78492740a17a058891c162207058807961a93bc72e6f60d802b478405937b35360aec0f3db81f4e3a50815f207058881468d8e1c9de2c182b84fc0fa8e33920f0894638703e86502866f640e135c9de6f61e10f08e482c1,0x169ab439214b331e106500e61e805513bda6a3c269a8ee9a6a07d03e13bc7844ef69ab4a16142c14819c903280aa2751c905881942751c90dec81c162249c3c8d4137b01cc1542c104982a80fac351dd13bd0284e01e10ef83c851b6891720e0304b380824da822a2,0x4774075] (by decide +kernel) hn hp ⟨p74 hn hp,trivial⟩
def s76 : State := ⟨[143,271,233,169,204,203,190,165,229,248,261,278],0x200080880a204023000c1888ca3422f222341fc8dcbaadce9daca6a81d1ba083549a12d5c2a02263040c20281a30004002008100⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p76 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s76.OK f) :=
  refuteChunk s76 [s75] [0x126381e542e0cd24d81940fc38706782b4156d4d0f234cc970d3e50b8e1da7c0ad03bbd41a669156a08ef8818d29481946c5f62c11d11b8563ea17277bd41862f3a370946c9de2c12638ddd4060790bd8e1c75c2923708a480fc51b2022d000eed430669c90e3aa3b,0x11491bc89ca0cf067bd4015ad36379343ca367086a08ec877407b03a8a1c6e636f1608bec818d291d70b04de440c17d8ec8582b3379d0bed238d4d1d912e05823be37b146c324c3103e0ee96663ba1608344dec0cd1dd064819a9011dd0b045f64ef141b0f431c07e,0x104981e40ee4f549383349eac3e03f1c900ee6da266063876c6ef27783440ee4f50561c74a36d414ffce2015ac35618acf92380ad067b4cda32487277819471e0ad17dbd041544d117d833d42e5031608ea83145030c213bc3500cf50b9b9015a4ef05513805f68fa,0x1284033ce486da7a51b589fe7082688799a9a09337206a01220cf05628e85f63c206681e586a6ef2549bbc73e17b03f01e4360c3551d0beda8407e0d8024053c29e5a00f080fa0cd26b9c90e10b3e06793d5a9a09114f81c924e09136d16c41a20d1049824e0bc0d1,0x159f0a6c19e0cd0498e8d1f439f0d801f89aec351db069967c6c369d28e85f61b0048a0b078417f14f2c14d86a3a0d80bec1220cd28d931c3500cf055b534a364d70bd85dc3504d70bd85dc3500cf0669c9186a71d36b0244dde4ff2778ef89de6d60550bece10091,0x41a21b051d0790bdca3a2f70334e0280c04801e56801900c8033415a07938b35045820930d8349ca367246a6946c58229f0498335a9a71d2020790fe451b2d20a483048da06682b40ea0723f92ca030c3ba57a02b49ea927] (by decide +kernel) hn hp ⟨p75 hn hp,trivial⟩
def s77 : State := ⟨[191,271,233,169,204,203,190,165,229,248,261,278],0x8802206023800c1888c23622f2223c1dc8dcbaadce9fbca6a93d9fa083c2ba9ad5c280a362040420281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p77 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s77.OK f) :=
  refuteChunk s77 [] [0x11c33434360d4b7a5391d1e607e056c5940c81b003c8ef8d8671d38428c01226fe402021876c3a26a19fb146008f38438e412639a50a1c7411207c0cab52c9a451b1dc8aa415a19503e9c145585e228d8ab0154a260488654e10a260489c2102851b066a8eda9a513,0x103c86c923851b0568ac877218b3828e7c36407b59301d051c17b51d06c012218b48e0335a9606425c9c7415606105581ed87cc0e25fa471e846eb066b0a52380cd38e9334a36701504a3987720cd59f24707721aa25f8ee419a0ad38428c01228043e31c142f439a,0x159f0ee431ad460d50ea40c87ec0448218da2d4b38ea85015af4259f1c209ead4d51d8bec1a4d191dc82b5a506b215102b410c07e5a020b0a36a3b69401f8f6c6b238413394764cd480946ce10d191dca4712023c21d0946ce100ac5a003356801b248e02b587a07d,0x10f202b4dac1930448a4453a19303b9bf832aa3b03e146c0ee0ad51d350c7620ad3828ac85360790430ef967c3b968e1b441560776a693d541219568e1b441224f503f3d082d2d2759f1b0c3601990caacf815ad4382593380ee8e33619c74e102a20498efa2c2701,0x140620b011e8ee17da79cb62e4703bb0c54127d114986640eed4b50482b62cab146901ee1e8429f14b34816669003f91c154120606a1accd4283a23748e881262fb48e35351c671d38093fc1a271d36b28ec0e82fb14d86547843b90f21c21c7a7f228d8f08564a09,0x251b6a59c04dd23a247b946cbac4ff0568790818f5917d92f40f23be6a59c74e02c3e1d9146d67c71d3808634772a2604334a45f63ad] (by decide +kernel) hn hp trivial
def s78 : State := ⟨[271,233,169,204,203,190,165,229,248,261,278],0x8802204023000c1888c23422f222341dc8dcbaadce9daca6a81d1ba083409a12d5c0802262040420281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p78 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s78.OK f) :=
  refuteChunk s78 [s76,s77] [0x11590ab1a824b81df06a1a820ab38b1c20a060cf36f02180fc80c28d82b4dbc08603f02a8e3a0cd48e289ce3a1b20d901f944e90a28d8334e102ac25f818c0fc91c0b401f80c8b3e6a58f08e10d4b04320109a4d4b044946cbc451b066a47015ad4d27c8bee710811,0x138b135c35c3be3841bdc0fc0797acb4b167c7086a1accd3ea08b51d1c209eac4028993d41a20cf38413e49ead4327ca47185071638403449de6f6281935c582d4228d9c74dec40c2778ab03546f769f1c74e2c2ac05697b8e024f927593bca260aa272acf87840aa,0x1047940c974708066a8ecde40cd38b1474e0a6e42040e8c19a09304981f03644d739235345f60cf28e9c74a364d716087903c86f6277834875c1b003ca3ccdecd4338e934836071d69cac51834d4303f0ef89ea0cf2898ab09a40cf6a1833d87c1a826bacf9a246c3,0x10c98a745584d22cb8ed0d943b537f28e90181b00ca8244a100cd614933432a09140a1c585342ac2690244a0670851d946da96513156459030409325a2824a3a2c451392583044eb4860b10de440c27593e4a26c2926686541224f926913a8b9a81438b0a685584d2,0x128d935c5643b5277834819ad4351d9474a2640c2060790e486f60f2350c11e29d20207909a40790d91c91a9a7240d5024d412a3b28994209de2c1504a8eca104eb03d0a74e3a19937b142147651326901e8e48f41049b534f6829d1dc0b103184d21591c589d4708,0x338937914203c809103d81e92184f53921c200fc4cd1da946d476d426a10b043c84d73921c90dec6f60f2146ca3a1b237b350858251b0f2135c9ae09315634d4d98705] (by decide +kernel) hn hp ⟨p76 hn hp,p77 hn hp,trivial⟩
def s79 : State := ⟨[227,233,169,204,203,190,165,229,248,261,278],0x880000402300001a88c01422b2203439c0ccbaadd6adace6f2153ba083429a10d5c080a2e2040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p79 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s79.OK f) :=
  refuteChunk s79 [s65,s64] [0x138e8334e100ad202350d2387082840becdac07a28d9c74e102fb69b23cc58881420213e45f670806903498820710359665238a143843100e100ab50a1011a9a4f9620a47182070820213e41a42b8055285074606b2cca47099cd4d6938334e100ad27c8bed0024ef,0x1030a829a8617c0328ee499ca142023d186f61956a39a8451e8ef5000a7c706177032bd08752c1e030a8280e817a23a8a4c0fc4ce401350ce3a2fb6a6bd1832ad271bd85bc99ad46249019099a91c1d49284974d27202351832ad478273d540caf421d48beda9a0d1,0x10498ea4784b2a2648a7c1263b61d328505f60cd056b00c33218d0d906a9a80b350f21c74dac51b1d48bec19a1773779708354d4d693b4b05820cd360833481006f4051fc91f829b0498f08e3a8013844e200d86e948e0a4da7c2fb1d89ba419a70105534b0da2802,0x11e10650a105ee3720f096800cd1df0b101208011d0865493704b7a10dec536177066824c36416f02685dc2de1aa0b786c812604d0bb824c364d4d17d8334e3a3a91e106547420cd36401f8fe46eb8258deda728e24798dec0fc71d0668f08752d2d5951fc9a9a4b0,0x19c482b50022b81591fe8dc829b] (by decide +kernel) hn hp ⟨p65 hn hp,p64 hn hp,trivial⟩
def s80 : State := ⟨[223,233,169,204,203,190,165,229,248,261,278],0x880000402300003888c0142ab2023618c1c0beadd60faca6f4179ba183609a10d5c0882a62040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p80 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s80.OK f) :=
  refuteChunk s80 [s61,s60,s59,s62] [0x116202b095880c28d81f80f891c3e70ef9a8451b1df06c81540cd289a0105884f5066946c5884e66a024709de3c23f88b10784c3d16205dc9de0aa066947587a4e605513bc19a2c41e493a87920cd40e0b10158d4d416146ca3a50916202b419a4f50f44e267102fb,0x15098ab16141912671330332b3e0d92ca8ba607e3740ed43640aa6a12cf90582c10d902b45822b828d947419ad3548e28209ace3c1ca0ef819aa2740e05e80c60cd1daa4280fca0859306289ac4ba03d1ed8dbc4cc1df033544e81c28db4fc0fa2ac04106989ac3ae,0x105690127141ec1da8a642f407604893989d482c28d8a6c12682c59f2c992140931d2a8847847f11620f0987a2c40bb82a89f251d71f13241263b51d901fa2c83be1dab92a2c8e3c1da8e740fc195717bd0983c19182f174cdd009302f81792026cf1398a7c77c1aa,0x671616d0489bac0fcd4751d28e80ac1920569bc858851b6a392747821940563d65a9881c5930ab10282be28d93e4de408a40e0a7c7480905098f056662ac03e2c9901851b2840eb415a2c115c1474a360cd40e0a7ca36508066a07053e51b27f946ca122c4] (by decide +kernel) hn hp ⟨p61 hn hp,p60 hn hp,p59 hn hp,p62 hn hp,trivial⟩
def s81 : State := ⟨[251,233,169,204,203,190,165,229,248,261,278],0x880000402300023888c1162eb20036b8c1c0bfadcf8dada6a0151ba083689a10d7c08022620484a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p81 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s81.OK f) :=
  refuteChunk s81 [s67,s66,s70,s69,s68] [0x10488af81222be03a34d5a4e81428da0309d42be37d02a89d480c1df1c049fe4952d3b51c3548e305534d56663c20499b20b620930268124d870511e101dc1225a70390a6d6803c260e81dcdec18c20607905f64f50381031a72d124852ba50182c16a0a8ed426811,0x1056c1460a24cd37b01d012680c0d8135c360c3d0498e5c5824ea380824c15ad3515f02a92023c261e8e8da1a29e2e20af898ed4769aaca163a09340606c0b843871cf86c072e2c4270024c15a07d03e0af80e809126882440ee4cc069033415409103a31040ee814,0x127502440f21b0160824c158d2715106c15e88ef37b02a9a244ef0550f08d384d728d9bd800407d620966c6b67b303e8a6c582c4114193fd24e0930c913bc15a3be2660ef895c3be1cb92e077c3a316201e5a1a80c37b1bd80e07b358e82a853c6e41db307586280a,0x19c64e2e7153899c430c58827fa380a8e88180cd03e81ec15a0913808ee032080c] (by decide +kernel) hn hp ⟨p67 hn hp,p66 hn hp,p70 hn hp,p69 hn hp,p68 hn hp,trivial⟩
def s82 : State := ⟨[225,136,212,236,169,204,203,190,165,229,248,261,278],0x100000008c0000412301011885c45c82b37635f89ac0feefcd7deda6bd35bb758b489f10d5d0c22ae0440420301010881001000800⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p82 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s82.OK f) :=
  refuteChunk s82 [] [0x10b79051a58b30364023c728d121ca06c836039403aacc00e25aa25f8ae0dac5c22649b20120d212e106c82ea0aa2df105076a2ac8b28ed411e3c91e08b10ba807671e9751c5e4ba03b12d51b86d7696023cfd85c269610503645aa25d12d4570c3305528c4808411,0x136f132494e49e2539324930580402351cdbc2c425f8ae0dbc2c405602a855880414f0e50b84b36031817966c4a85138ac987e5c205535209d4b200479324f9c8fc6991b90b84414372023c76a0901e482407822c468902408288ef15f1b20114a0a4061b8457c6de,0x105602a853a90040602a857091b0550ae1a764ea57623e1a246cc2df17095d88f81560ea5a242ac1d48699c986e42e423f1a4a4c904823e011219904834b0dd880c68912a144e91b1c396f833280c254127544e1b247c1324dbc0aa3721b9034c4bf04828c497e2b8,0x125d27d493a1930d91b781544892e1135d0084c96188b116400aa2753d40ba6c3f56fbd41a82a31408939435c1a22750b10e10414576246d1f08f847c3448d8a0890329e68d502ac47c1bb0b7c3b559d92e834cb3b048353162a6c8496b5310186de0552c10120a31,0x12752c405880aa38420b08081a6148a8c432a4a70d802416409f5406123c57019303b06c8dbc0aa47e347d882c1105520311f80aa1e4a449462d3b275350434c2c403b174d0281a669fa8c5022d3b0d134ec9d42c43840a4477239f0c99274120c4103b23f036480c,0x17a80aa47922c441634ec3442c438434ece104ea51886c89920aa] (by decide +kernel) hn hp trivial
def s83 : State := ⟨[240,136,212,236,169,204,203,190,165,229,248,261,278],0x100000008c0000412301011885d8dc80b75435789bc87eefd77dada6bd151b75cb409f10d5d0c028e4440420301010081101000800⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p83 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s83.OK f) :=
  refuteChunk s83 [] [0x10550240b841a66a08241880b105188ae01208fc0cca8c5a98b3e0551395a6c090594022499cb3e044a4711f81a2272ac80b7c4ce0d323f03642b868e02243320906a60241676d1625d0ea5a384b556f8ab14621a62e106641120905980af81580aa6202448808411,0x10d82d001206c349685e036008b48913247925be15c023d25a3b50ca85f07289122db06c8fd8b3047e282834cb3b0480ae0364d1625d0ea496008956fa800b902ac2e406c857016613d9b9034ce3e49693a87921b259b353015480c272824034cb3b27502b0154090,0x11590240158b300552031614687471939499c3a95850e51a522ac2690ac83641a66a624b567c2ac48e16f85583a90d138f9c60b3e044a4711f83940d038c12246ec69b34b09308e6366133901849d477b44d0186cc2670e50dbc0aa3f62c3cba83c92ea12c07923b5,0x156fa4b4ba01a62558f2476a92d479b8f8364404392174c752d4369db50d41491c47e13a9c7c9122751c20808d4c6a40e50dbcd3b40613a81546ec40a3530dd84ea2d006980e61520482051a82a312690e70154d4127523f03444e568985e09ca4ac406175011229b,0x1408a044ba81b259b023c332a3171f0689a5c4d271f13a855829d04834b0e2c708505349566ce3e0d913a9c7c3b42e4135c1202b80552cd8818e3e0d913a88085d447e13247923b50d931003600720d30a79a521952e10f2564a7f904486c834c8fc0d30ed4360090,0x125d06c011e5c20d31708360090] (by decide +kernel) hn hp trivial
def s84 : State := ⟨[124,212,236,169,204,203,190,165,229,248,261,278],0x10000000040880010402311005881c05c90b25434389bc07eafc57ded66bc151b359b609f10d5c0c02060440ca0201410301000081001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p84 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s84.OK f) :=
  refuteChunk s84 [] [0x125f97709ca51b1e48f250081b216202a8b844d71e48ae011e2b20d91ec4d92c3c5851c203644ba1549b5c5880aa2750bec8184ea0d32050a365d00d31c5879216615c3030564e3e0d9393857080115906c90580aa2e1135c7922b80478ac836440c17d90448083c2,0x169a2c803266d758aa448dae7ec15c0e50154b20272a8c48222fb2752050a3671641602b10021a026935309d42c438410445f681c20623a125aa315188a48bb82fb16230605581a61620ae1e805ca0d913a89920aa0d92c405880aa3840bed0580904088becb48292,0x11e4a031a8c4a669a1691224b3515920445888142ee13a8ba05c8489177034ce3a50030c011ea0015938f83640aa2e1135c7922b80478ac83647082751ec4d92c3c0d91be83646fa37d12a00c66cc1ca170987e0ac2752c816602c40d3023c11c6d7034939415408f,0x10b80e508082fb7a013a96406d42db02a852407e408ac80dfc2fb24d810c2b4e4c0552c28dfcb201e486c87921b250002a85f681c69d8bec99207e40e16d8364b204060ac811e2fb6a60ae10223c90d9069811ea3117d822453c92d1622400dae2fb162204434cd3b,0x14048b105702b225a9b890222fb2ee2c981584d225f0b110282c40420ee41083c916202b09a47081dcacd50126e225aac98158b3e15c0ac925a6bc264ad01a8e6ec208b5184e26bc3e882a8d764c904230fc98808628d8bec808c241ca1bf96403c92062ccd87e40c,0x4e102c448d8218108b2b38434d08085c826486985881942e10f2410c70826712fc99c08415c0b101542be0ca13a98484a51441bf89a40aa03eb8c89a481440513481082c43760bed66ab2a3612cd50120ac05512fc7726c2] (by decide +kernel) hn hp trivial
def s85 : State := ⟨[152,212,236,169,204,203,190,165,229,248,261,278],0x1000880004402301001881c05c80b25435389bc07eafd57dad27bc155f3d8b409f19d5d0c42070540428301110080004000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p85 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s85.OK f) :=
  refuteChunk s85 [] [0x159b0a887922a259b20316404ea40e02a853e5b617d82a8992d482de0a7c15429f2db01f80f880c0c60a7c4c429e04206300fc18826482a89300aa1da81f0b9080c1cd82a85f64e036f2c808189c614f3494ba82872752c813b408425e8664104c3f03e0620364c3e,0x151d9044e0a8f8408aca12384ea17dac8187e4cc2060bed640e401da82a98800862e4233097a2a22752c810581b040e063031807c48e1c14d9818661f9c14520b2028d924cda8f510bd30fc0f86cd247946d1f080c692b0fce0a4117a8a3e0e0a4b828da0b08182fb,0x11510ee45440aa4819bccdd83c91512330dc451b37f34d85f63b937f02a905880c0d91b509704110cc924d86018217d93a96409fe2d03890b901b240610450588cc3e71bf897a2a241623316408fc1dc8a8966cb2027530d450e7f9479a0b0e106fe03b0ee41541b2,0x5a762fb4e813240fc07c40e1f3901807e2e106213ea08428da7ac7364c905510445f62a236f02a8df46ec03e351941479e267133903880c2ea13a8de6076] (by decide +kernel) hn hp trivial
def s86 : State := ⟨[136,212,236,169,204,203,190,165,229,248,261,278],0x100000008c0000412301011885c05c80b35435789ac07eafc57dada6bd151b758b409f10d5d0c028e0440420301010081001000800⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p86 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s86.OK f) :=
  refuteChunk s86 [s82,s83] [0x126b8ae0828c3c2e40ee097e08f3db17089ca91b375a448e1037e1590f24f6c2b20479b5920070815f02405700ac2eb24487722b80bd0ac81546fa3721758ba04044163d3d236814375a449a764111621b912248142ee175922491215c02b10585d020a06ca7102fb,0x1156146c5701953758ae0116c411dca0b01208014088240e106eb1d48654e10a3141620449ca1a60480ae07822b81dc8240e102ac28d90510024ea38b1c208233897270e501542c47270ae10587f95982cc01580aa496a01058839425f8b101580aa7271c901545c2,0x13840af81204ea3840ac880881428d8ab0120d3f61f8665462d255188241022a31408946c120811359135ce102ac36b023d66a3b93842cd4120d41408946c5701953758ae0116c411dc9c21a7e82c38402a9058090408b104e10a31408a050120d4c1dca031880708,0x24ea0d31c201204ea] (by decide +kernel) hn hp ⟨p82 hn hp,p83 hn hp,trivial⟩
def s87 : State := ⟨[136,240,214,236,169,204,203,190,165,229,248,261,278],0x100000008c0000412301411885d89c80b644357c9fc87eefdf5dbea4a5151bb5cb40db10d5d09028e4440420301410081101000800⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p87 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s87.OK f) :=
  refuteChunk s87 [] [0x159d97510185c8696139505880c0d335209de1aa59520b01266ef277aceda74b3648e20b034cd2c277b4d811291c59d8f2609c2ac6a62b7d6763c9272ab7da981a66202448a30d2c47e024167cd4c1609bf457c4e504823f099c08b377b5301202b848934cc9ea411,0x159b24481549121da175053ca3169b16f944e3c92df346499cc4047e2449a5882c1e4a8c5c80b3e6a18e9546280c2ea0698ba81a2696024d4625d46202cd835482c48e20b0dd8c314732ced4263c94061278792d3b6a19b3167cd4c4060a78ba64ef69a13bc7926e8,0x16a69c90dfa9094162044e2c5135a0022d462c404161bbd46281139213fcdfa4fa26b97b89ae2c448902b09ae3b51d48689a66d3648e0b056803c16a6b074dfa81c6a405d1a16b3b47e13a8570b3615f0240570d333e713e8e488fc406146188081c68c23f11f04ea,0x2d4d2ea2044360c1d277b07412682c1e093a966c2c1] (by decide +kernel) hn hp trivial
def s88 : State := ⟨[249,214,236,169,204,203,190,165,229,248,261,278],0x880000402300403a81c01c80f2543638dec4ffefd7ddbea4a5051b34c3e0db10ddd0902060460620201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p88 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s88.OK f) :=
  refuteChunk s88 [] [0x128d8209a9891c38206291f01998b12cad1f02ac1d30ab16568013842490582d3b1d8a4901260931d930951de1b013286a82ee077049b0cca366d6277a00478270826b1c10a363b615623e074a1b20cc946da7ed39047933455891c3840ea45580aa277a071a9a411,0x10d50ea41269243fc93987644c70551fe4a363c115f131d66c0aa3fc9fe41542c128d8ea477c71638230fc33207c6990ee476c2ac249864d0587013f61b30a367080553d44d947080ccb4947724bd69d82410385ee38434ece3a6d64921bf41204ef272b101a983a9,0x128c28ec5585d437e8ec835409028dc1440f670869c89e434482c4161330e108110c841780f86db1df146c77c708416349c35482c4089bf5a983a503b2070e0281c25381ed65681137b8ed83541926a434ed6561aa40e1c1076a51327fa47099a7041d88b045584cd,0x11620649a7e82c26ba04503808f03e27ace1082c69f9330588d2d03b86c162a2c105620b10226fd4088b0542e0933640ed45884cc047931d87e07b3808b11022b202e981edc96b2b82c81e812681182d864876a51b14ea04435408f28d81ec360d3f59013a8998811,0x2d4d1d92cd899851b1609c9187e2ac48e174c33282c61f86c0de4b3605620b1022d4d37eb1009de51b6a6b49c35482c408b0fce48c3f392146ce3a6fd28993fc32407b0c901ed1f04cc] (by decide +kernel) hn hp trivial
def s89 : State := ⟨[240,214,236,169,204,203,190,165,229,248,261,278],0x880000402300401881d89c80b644343c9fc87eefdf5dbe24a5151b35c340db10d5d0902064440420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p89 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s89.OK f) :=
  refuteChunk s89 [s87] [0x12701701c90c1a59002a90186cc37b9380108b202671c2030c08627aa4709f44e059013d4df46ec04313389d41b224dabf8f7c5d46200e418681b259514601544ef0d927b071105e62030d16543c98b20e2209c5c837b41507101b203d2ca8154b3641634ce7103be,0x13f61fb03104bd59b0f249de4e037ba03053c08437b31016543884f41f9031105e59b1c9103880c37d13d410c4ea055207101808605530fce024ce58a20309deb366991c20a264ff59b1bd83084ef14f8620154d4669cb518decc260d910449c0d4661f93a83608f8,0x115c02b05882c1056174058818e6a693e924882c37f0ee43640aa27790552380aa58a2c69868a0a58a82a9018b203711380e10b2a1e4aca877280c59511d00fc086590144c82271d3841b888224ef1e497509f482c384144c822d274161ba1a8c82c40613bda8c82c,0x16939c74dec4e004802b1018d270c824901580aa2e50ae09d64113921fe85884d2] (by decide +kernel) hn hp ⟨p87 hn hp,trivial⟩
def s90 : State := ⟨[250,142,217,236,169,204,203,190,165,229,248,261,278],0x400000881000406700089c81d05e83b24cb5bf92d27eefcdddfd64feb51b34cb509b10d5c28a2060450720281091001400800040⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p90 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s90.OK f) :=
  refuteChunk s90 [] [0x12779c2098e9f50bd9b050023b51560698ba81aa3840ef9862c3f0551c045882a90c381f0e027011621c04784c3f37201f4126b3b40893bc8221b21df203057cd4061f13a90082be6a00f0877c2fe3590ab02967082661bdce107080d90f08df43c21df13bd66c2fb,0x14089c209984ea3808f089de3be404ad005882c148e13318804c71df1bcc784b3b2779ac411e2ac1df417077c2c415c2cd41581aa25f8f24126c33367a4707843923e50af81207f915c34cd018c1d59b0f08588d401609c9082292d40886a8126b305958b04e48811,0x159b13bc364d4d2088f083540ac2541bc8de41aa1e10b04d9e0902702470dc83c239206a89de0933791bc983a0ac1e10b05a808010322011a8c80c0481c907842c16a024b523809026627ac74406440093a8e024ea0320ab01204ea1e10ef962880c0562d0101291c,0x22c10d913bd66cb363f22cd90186c3368a4b4e48b3659b06a9002c1d1df1c91a304cc2f72cd89ca2b858a93bc7843c148e1c74ba8802] (by decide +kernel) hn hp trivial
def s91 : State := ⟨[258,142,217,236,169,204,203,190,165,229,248,261,278],0x400000881040402788081cc1d31e8cb2c5b43f92e4feefc5ddfc65feb51b34cb50db10d5c68a2060440721281091001004800040⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p91 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s91.OK f) :=
  refuteChunk s91 [] [0x147c205125a5c803bb4fd0224ef372172034cd2740882a89921aa68f9c2082251b1e113311b26d42ea0e309924b520a8beda644cc5050e30e104a61c61c2082a51b699133141438c38413be0bc6b80551c20a364ea3840bec99905e0551c0587ab4027786c8588b36,0x13841344a367ec38420312381b217d8191878b350318beda66c3c208946c98e70840613a8bd0090384146d6808142d88a2c7522ac6991c207843be2ea246d0221aa1e10698fd84c928d9bb09d408f03bacd5012c000482d01a4eb3b2778a30120411056146da8292d,0x946d1c43a92ea1c2012651b03b8b105f692d1da97341263c216093bc0ee3b559d9c04ba83c216213bc822d4d0481c20a36b4040a2044a36d252df0f0834c6ec275023d012d253f1024015470128db50525a8ef] (by decide +kernel) hn hp trivial
def s92 : State := ⟨[149,217,236,169,204,203,190,165,229,248,261,278],0x8000880020402308081889c03e80b264b43a9ac03eafc5ddfc24e6a5bb348bf09b50f7c2823060c40620205014002000100000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p92 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s92.OK f) :=
  refuteChunk s92 [] [0x126b86510223941510b10328d1927501f8328d3b266230da721941e48f096760aa04213a87841948b135056562fb6a69010e103b91511c2077270827502a80f67160ca02a925a2c40551c74de4b2b03c8bf925a3ba2660ef8588d4d0c8203077c2a203b81f8822809,0x125d0680324e4b26ba3e076c0847250ef80ed04e244bd4097e1a082897503285d436da3e10181b003f1c21c7807e47c392c9d42c45958a8853e80c05501f09c018c1de350415407e1510a7d1f007c4060e1c8d28f81df133058807e7a824720bcb0458a868162a5c8,0x103babe53d62a21e12784d90d2c61e9c9168105e58d10445f6d3f68e0a6102880c25a01dda821a258520320bcb4068e01dd6141b02e430f49ae194496868123872426b91cc97ed3f04220709d407e0d00bec31807e6a60ee90388116a696d89ae1a02ea1c2058802d,0x14f5ac293c22a214fa3e015480c03e16a852427d687a7ac3185c214fa3e10380aa40601f93d69e11510a7d2020aa38401f058880426893350182c440e131c0fc8f826b8ee87741a248e0a891f029f2750e880e84b96a0935d1f029f24fa4705fc82c3840b1099ad0f,0x10c081ed2484a936b0b1054419440212fcba8077375a424e02b2025f8b1125a3a9042350c9726e259b1349018b2b0b98a7cdaeb36162412d87a91c71e23e0530b2b40612aca362c4725c1789a46db6a6acc04e2b2b40612fc58819440612fc1083a92751f742aa7ce,0x8ee5a9a71d20a9011a9aa171df24b49880aa20a9011a9a2fb1d48ee834470861e935c9ae41161e8a4875a1a269601d8ba8a0d3840ef876ce4c13f81d877c1a2699904587a5d403b86c098e7081622cd8dbc19236b8650e022c4] (by decide +kernel) hn hp trivial
def s93 : State := ⟨[240,258,221,236,169,204,203,190,165,229,248,261,278],0x8800004023880098c1db9ca4b6c53e399bfefeefc75ffc65ee0f3b35d3c0db10d5c4a02064440521201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p93 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s93.OK f) :=
  refuteChunk s93 [] [0x14061ba1238b3627f93d4792d2624602a810c0842702470364d3b0cab4b0dee6e248e13d436480c6a638f9a76c2537134e47928fc0be1339a583c90d51bf47921aa3f88ef92382981621fc5a803c2160a471a800ac59f0a6c32a6f737134e476a3be056144cbd0415,0x10d302a92388146a69bbc118b302df28c5a6c7e9044b4d91c65be28986992243be3f212f51f87ec6960218fc84e069602196088fc5854178fd8b3048e23f161505e5821f90b8428e69da471a764bd0431380792e3026b289cf9cd2637445854129eb6189f389fe3ad,0x137b1c207747f91dd1bf476c0ac0481f64e101aa055139831818a3841ba0b904e00c42470e105e814d8655a723b91df02b12142922ea1bd80fc5d414906647624ba59b13992381b0400c59167c7081df06c8dd82ac6948ea432ab3e4009ba0e101aa2df0ab1a28708,0x11df2cc076c6f615602a9a9a1b21df0ab03543b627f8af877c1aa1db13fcde4d4351d81785181952e40ee4e103be055247076c6ec48e024c76cf5736b06a834c2c43fcac1053619569c8ee4e103be1da0629a863a90431c20ff25be69dacd8e107012dc0af8364b36,0x2b281dca3ccdfc708] (by decide +kernel) hn hp trivial
def s94 : State := ⟨[246,221,236,169,204,203,190,165,229,248,261,278],0x880000402300009889c05ce0b3443eb8d3dcbeefc75ffc64fe0f3b3497c09b10d5c0a02060541420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p94 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s94.OK f) :=
  refuteChunk s94 [] [0x10d81ba015491c6a1824c3323be1e102b125a2c16a69bb166d05e48906c92384e628d8b101581b226b1bdda8e29e0cab4e476ab3638202a90386f759f0e40710d393e30655a723b526b2070e0a3ad055146c784d4c38213392363be4022cd90388041e48b10a26415,0x10cc9345a4a8fc268821815504e69fac81238e4a14d81f5a8ec3171f0f2566c6e80552070784d4d6948a6d67c6ef4892c80dded124890ef9c7c91225a0ef83543b64fb13807920aa267061053716561eb50c76039025393807922990cab09a09cb3e6a18ea453e3a9,0x138e9bb0364b3348e2470dd8b2082f413832a3b91df02b1a241881db02a91f87081d48a6d2382b2590133900292d0d835352384e60d51bd87923ba049a470582a180550a48dac1991d486a85300aa1609bf50023c240a146cfe22c105617a09cc0aa0431bb010c6b4,0x137b1fe4e3a70838e86a85363a95998ea43102ac03f0a6cf926eb38406c836105e2e020b076905e0bc12b0792e4c6a31bd900271d3841c7435419459b13990025ee48e2471a584ba38e8a4851e2c125d2005a8e0aa0550b04e3a91c40a139876c91c4012470364d46,0x11e10b0502851b28ea470154d3f0d91bd8dec4e005534cc5886b40cc92609044bd3e4bd0031808648e200564081c59b1bd87845ee38e81e82c86e23e30ef8154c1247b8ed85887f90d51fe4e1091c38eb50c7523b40ca8ee5a8c7f9] (by decide +kernel) hn hp trivial
def s95 : State := ⟨[250,221,236,169,204,203,190,165,229,248,261,278],0x880000402300009881c05ca3b244bfb992da7eefcf5ffd64ef0f3b3493d09b10d5c0a02060450520201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p95 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s95.OK f) :=
  refuteChunk s95 [] [0x159d9c1547680a27f8b045703c21dd35349f408f2f4105457c7160478af85702ac6a697403284d614f17b8e2c41517f133032a3b50551c20dfc3b937b8eb4dd00aa5903518e083b537bacd81546f7055135882a71d69d1bdda723b526b1054decb3e0d90bf87842fb,0x16a08ed51f827b71f244877c1aa1db144da4ab3669d9ba04ea5852470578dd0d3a15c17b8158b300552cc1a76a3161338f8dde3b627fb5349ea41169d9c10a2608b3820ed8e0a19471e1380a267051db06a9238811289a4703287242088f08e1009015c0b05676705,0x13dbaca0deed410422471a746f76131bdd4263c927020300eeb3b5098f25a82d430cca0312024a3406349609c4ac03934ec792d2c0d51751a526ef692b448332d411da9bbda4a6ef1ca1338ba83a971f2448752199509a44877cc2659d9bdd2386c90cc865609ca13,0x21aa1db3520e48c3024c0654570d470551bdc76cb300551c91a9a4fa2670a78b7cd2c4060ed831105e61f2c80b7c5d41db244834c7ce518b4ed426d25] (by decide +kernel) hn hp trivial
def s96 : State := ⟨[206,223,236,169,204,203,190,165,229,248,261,278],0x880000402340003881d01c88b646363c93d2bfafcd7fff25f4279b7593609b10d5d0882860440420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p96 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s96.OK f) :=
  refuteChunk s96 [] [0x135f0e516806ec1dab50c96a3b504796749745d46a196a89584c94061ba0ba808f36f30cc792a311df13fc5f60ac0550b10b7482c0552cf941407982f2ca9a8c6e81dac58567c3b517f4178998d321da8bf9018b4059f06c9a7280c03d9fb09923ad0552cd877c51d,0x128db0f85880ac47e2030dd818660d1bb031105e5901f387826ec2ea23f079218660731022cab4059520320bd04e147175098e6ec0c438f1640a31375b0d0930d141c80e10120b2082f238497ed2e56f9750dd63b5377b530d923c91da8a7834c4bf0481f38ba869b,0x103e1b6d2027ce1df0ed91f03be15906c8b543ba042207015451b0c701dc5640aa0c91b6c0f22b20550ef87742fb289a0b077c3b669fa0b058882c4160ef858807903b28c45580aa4160ef876c6ef044a83831880c27320b077c3b616213fc9cc1921df0b107740aa,0x10c61fb05880ac59b392810807e48e1f3877c91c04220101541b21462030f9c1822e106a901807e] (by decide +kernel) hn hp trivial
def s97 : State := ⟨[223,236,169,204,203,190,165,229,248,261,278],0x880000402300003881c01c88b246363893c23eafc57ffc24f4079b3583609b10d5c0882860440420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p97 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s97.OK f) :=
  refuteChunk s97 [s96] [0x140a1bbc0ee0930562cad25a2ac0d3301834c07e03e82416562c41e10ef9018b2a1dab49875a07740602a9018b2a1da8b04fd86e216202b125a0825950ed4a3607740602a93d080c58e8ed45826e21de0b1015892d4060b100f25d349682b01542fe20213be7100cd,0x128993fc5f617a4021f48b3c51d0c702b164c186275201058851b2e11381640a3140206009ac3ae0d302113d43be48dac983144e040a146ca3651d28993d48088fc24797510081b20ca82096803c24061bbc12680c5a006c20bc80403b86c162a6e81e10ed431c18a,0x160302420bc7ec82f1fb034d05e1c823f072038c0d32d01224a31147064c7531616a6824c9ded4848934b89de28e032066411228e1e0866411e3a96a1944c77c4ff1da81d80f84e50480698dfa18a272b9316768147261381008b20614024d660d483778f254623c2,0x16a40218d983a940634ccdd00aa59b13fc58851b6a0a448588d4d0c7177099c3bc6a4139966c6e840613bc5880ac0c702b06ec3bc1ce2cd966c0aa16234d122418e82f2cd9a907ec3f602193e8d484fa1fb16804ef4850f24ba84e50d302409ca0901ca205034c8ee,0x127782a85f6d4d1dd346501882c59b0b1015492d15902a9a9a91c27790109cc4ea1dd0b1057cb3659b0ef857c0aa202146c9fe4ff27282a9a9ab360470ae10043b55958f249fed4124a0ae032ad4727f9394154d4d2020ee85882be1e48ae187c0aa27f8bec9ea5e8,0xb8f12386e817db4cd05880c272a7fc5323c959b1ba015451b3f60ab1a8691c272b4ccbd0b36] (by decide +kernel) hn hp ⟨p96 hn hp,trivial⟩
def s98 : State := ⟨[214,236,169,204,203,190,165,229,248,261,278],0x880000402300401881c01c80b24434389ec07eefc75dbe24a5051b34c340db10d5d0902060440420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p98 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s98.OK f) :=
  refuteChunk s98 [s89,s88] [0x11591ba0ba86eb48913a8b901b21620ef8dec4e571901f0dec4d749206c876c5d61df0ed8354a13471aca89ded481db01dce3a3b659b02b09f43b61df06c89de1aa408a025a8cc4039212b187ec11208946c1583be37eacd92486f238ea4905820ac1df144d0582fe,0x11d30ed89f46ef27530f0b54b3e1ca0ac9a1e49e0448224b6c4ba1590a38b7c4fa0c50ef876c5d403e2004df4e3d1e48e4010807c0c413ac7823b13821bac0f829a275244983a4a86201274b4805e3d7274141c1884922741004d2626b92d476a5c21e49394154b3e,0x19c4ce210182c44ed023d24880c1df02a89c0d466a30b1077c1a26200b10bdc811048135c9d41a262017b88227040d01394154c402e42030bdc4fa0c91c581580aa048064984a4a71b71ac50149244890ae01542b80c70ac89fe9123f482a8120d4d2f70ed87924ea,0x137e8af812070427786820bc19069c8218544c3e0552cd89d40aa37b0210e0a18440e2028e08705590061815470450c2cacb80c3e50701e96561b01d92070e0881c27782a89cc81c47e06809deb0a26ba044ff26fd1e0b520ff24ff82f02a811cb3637e93e832451b,0xa8603543b640a0ef8dfa0aa04817509a45b636b0ee43541a615f0a6c564708] (by decide +kernel) hn hp ⟨p89 hn hp,p88 hn hp,trivial⟩
def s99 : State := ⟨[212,236,169,204,203,190,165,229,248,261,278],0x880000402301001881c05c80b25434389ac07eafc57dad26bc151b358b409f10d5c0c02060440420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p99 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s99.OK f) :=
  refuteChunk s99 [s84,s86,s85] [0x12020f24e102b83840bec8184042cf0ac85f629d15938922c428702d2448d9229d159389102808b03b1bb15f22a30552cf9c642b235db89056427a57c9aec9a45d659a8f2564c6fe47e202925a2c440123dc15429d04313101540841592050318c269c54e267103be,0x16a3820967cb3e16220445f6e242c90ac831818a3648e7c792084492244853a2b247c1311a8c2ac0c60628d7603e1dabd0076a2b8021aca031818a04238c89a482c1dcacd47926bb03b0f245702b24049bcc5f62c440482a925a81414e8bec792b264968ae0d866aa,0x117d9011a426fa372023d65680a3790a749d407c4891b5c9c06d702d101071e5c82d6300012007c0399f88b906a81cf0e3c0f80720481bc8de41900c524905f629a471a4905703c969a0ac892426814d238d65480924f0f245702b271124905f629d15938909a42ac,0x1047b50cb906f21e4823d83a4ea14d13a8df40724050210df407b275064811e4ea0c91b789ac6f2047a0047920844e81720df44ea04786480f880a4048f2410807c2751be89d407c0c9062832408f2750f0477208f0479b7831480a37593249d4b2b14e9b78f94804,0x15959720df44ea] (by decide +kernel) hn hp ⟨p84 hn hp,p86 hn hp,p85 hn hp,trivial⟩
def s100 : State := ⟨[217,236,169,204,203,190,165,229,248,261,278],0x880000402300081881c01e80b244b43a92c03eafc5ddfc24e6a51b348b509b10d5c2822060440420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p100 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s100.OK f) :=
  refuteChunk s100 [s90,s91,s92] [0x12ea06c141491c693a044e1029b049b4d183a811392146d83a8112ea06c053cb0a693b045022c114009c74e1051b2ea2ba48283c90d53044e102fb717a7ac7422ac384417962a6c80d54178d907080d3024d0223a54061c20e1029b6a0a0443642c42088ef88086fd,0x11e12050a3651b17dad0098e70817f0240e1082c4088f0587e090367933055880417f0beca36b401621330e104cc26481c40f2a0a384417966d05e59b0f2587e4cc38406c855880c58f9c20e1029b0d820512386d66a0a0448282fb69a2004fd81a6156203163e0aa,0x140e06a81261aa59b30fd0388146a6a4b49de9247261bcc35471d6a1931c15492d0499c049de1b24009395238814272b075058e4c50a1bcda8671d14d931cde60aa496824ce024ef0d92cd9a9a41559813a92382be480ad009d42ac0483534ba80932778ed45821aa,0x67153899c434983000903842070bdd05e5903074dd86d748e10552383b527513820bc1b259b207103870869f9c210383c21e13d0162b05e48e10560bcb202778b1077c0934060f0a0bcb3641606a966a09340606c0126e3e58a06a966c80c6a6b0a5028093] (by decide +kernel) hn hp ⟨p90 hn hp,p91 hn hp,p92 hn hp,trivial⟩
def s101 : State := ⟨[223,206,238,169,204,203,190,165,229,248,261,278],0x880000402340003880d09c08b652375885f0bfbfdc7fffa5f4279b6593609a50d5d0882870140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p101 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s101.OK f) :=
  refuteChunk s101 [] [0x127312a1640e4b3e70ae05642ac4160b0415a4d72730b0415a4e615c0ac8a369273708af815819936602420bc09014f8240d991650cc9f3876829f36634b04e6093471024077cb3e7250240d991651dab52166ce4a2e9b0f54131657252cf96563b638213fc5f651d,0x116082b49fe2b8156146d67c3b5595a0b16242c159501f8ba6b2003f06c142607a03bacd875c70426b82a89ae0aa5950ed8e082c12e98ed415a1b014f868812282c03ba84cdfa2ac15f06887607042730ae05640911d92ccc9cc7043820ed85707043820ed9a988e3,0x10c923e07423be03e0ed83143a60d106820985d41d0b9310584cc69da8c60bc7042848b10a1251b61f02b1c946ec59035314627ce71002114627ce38206216406eb3e728c5a90b1536f2cf967c6cc04838f8792d4c0d134ed4627ce3820ef89fe2fb16082b49fe4ff,0xb0f815ac3e0c906310380aa14828c5c96d3b3e72cf8114d3b3e70a420bc199] (by decide +kernel) hn hp trivial
def s102 : State := ⟨[171,207,238,169,204,203,190,165,229,248,261,278],0x8a00004023a00018a0c89e00b2d0373884cababfd53dee67e03f1b25c3c39a5dddc8822170540620211010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p102 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s102.OK f) :=
  refuteChunk s102 [] [0x10cc9c74ba6aff049824410cc270451bf45824bf2558f08dec0913708a8896a6e1160865010409037e9f8496a29f0569bf4a102c15998b04dec08a3840f08328b282f720081142ac0410ab01226cc0568af832870837e8f085820ac0561bd87842c1068834187e07e,0x13841fe8a36d0d3678f08e10d2d1561fe87840ad284021944c3c20ca1c201a23c215602b125ab3e0b00f08dfa6fd16082b503850820a9b8498880225aa0083286e12e3ac80df408637086501225c74968a7c5820511e106641260510480218e3a4a50280f08e3a5c7,0x11608f0967c7f228d9421a5a7f21e102b52482ac37ea8e810c7080689bf4dec6eb03a0b04e10d4737582441220ac1609420a3680237e8ef925a6fd1609420dfa3c23840ab05346fd16082b01a20d01562cf9a1a2981db0b051f80913e8062967cd2d04302b4e085ee,0x11620f080f60ac04520701586fd15117a05704bf25a8ef8dec0ac1608a8967c0d016082b07844c925a8a88d861a825d1b0c3544ba37e82440ee6eb1512070a107083821b90bdc0ac1620650e029091441a90fe408638e946d87e3b613489818228f338e8a78f904cd,0x13820ab01220d138e8b1077c7081620ab032871d] (by decide +kernel) hn hp trivial
def s103 : State := ⟨[271,208,238,169,204,203,190,165,229,248,261,278],0x8802204023100c5880c69d00f372371d8cccbabfdebdfce5e00d1f3583489a56d5c4802070140420281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p103 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s103.OK f) :=
  refuteChunk s103 [] [0x11de2cd45400894023d650280842690ab0112d190b8353011229d04213e4dbc08671e01f9a961b069393e5022a3b15134fc96a49b0c712fc36450803b93a96565c80d4133124e1a825420503501944819c90b3051b281863831892703b9420f9c8142752044dfa0d2,0x10398ea52383be6a181f9a7c0aa6139338f6c3a60d502b015451b38424289f22910c505e81124f94020ac9a869e840482b05640aa3821b0c15407e28d97087783b028d824c112d2969902247520847a50e585222a00d7146c10c1ae28da051680d3b37b0ab102851b,0x1380946d02851b0d82cd52380aa4808ec40de5aa047146d68080459301e4dac4b40d528e901851b266a04477818e2f114203147043922050a36a0925f824ce084b438ea490dfa2c104205fc0fa0771c3946c120b40408942099a4f96a181dc5640ac0c72051a86d2c,0x219904128ed1c48093e3146c0fc8e2055249c9ea2fb27fa8e8a360aa5a028e8784b4040a28e8b90090] (by decide +kernel) hn hp trivial
def s104 : State := ⟨[117,191,222,209,238,169,204,203,190,165,229,248,261,278],0x80000000200088080060a308205880c29e30baf0bf1a84e6bbbfdc3fede5f12dbf2dcb669bf8d7c29031701404202210101800c2001020⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p104 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s104.OK f) :=
  refuteChunk s104 [] [0x103f414432af5969d86c0e0a5ee0d0146c10c07e40e38f5a4e1b025c01f9a8e1aa055349d03881c2f7022da323b90430210e0ad47042207015ad4703f352163e08b5a020b0bc481405528e87847055fc9b0da98d3a51d1af8126d133828ed415482c6a4146c8222a2,0x135db4d40fc2b828d8ee50584ba406146dc783a928db44d0384ba40606c04fe170147064c1163b96a41c149340ad0433435eb2d284012cd566a705056a00815ad2804302100fc0845a020b0bac0ad479bd65c78d480ca935ca3607b15c022d0043a615c02b4a36705,0x128d8e689ae0aa0c1351c82251b049bd1877239a0d70e5877239615c02b41266c5049946da865ae1cb344c77205f4160a202ec7b6030024d424b1004528e8bac51b686a008a363ad416146c10c07e2671aed6803b9208935d63eb261e1065482251b5002070b522a9,0x24ce0ca946c772d435a020b1a6441128dad001167be3df06810383b51d4824c974d48696062082251b40e021872cd2c0c50e59a5818a5002070a3639a0bd02b4a364d71d3351ca365d4049b428a36802] (by decide +kernel) hn hp trivial
def s105 : State := ⟨[191,222,209,238,169,204,203,190,165,229,248,261,278],0x880000602308005880c29e10b2f0bf1884e6bbbfdc3fede5f12dbf2dc3629b58d7c2903170140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p105 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s105.OK f) :=
  refuteChunk s105 [s104] [0x171e8a6563a91c48520b077cd3b1daa8e90583be039975876a82c1df02b50384b813b81ac15429203820b072c0ad0551fe9a429e71dab530f9c0ad697392d238d3b69da4050290570bbb44cd920aa1d4a3bc154b1f03082a90384bf3e74179a7651b3829046710a3b,0x10c482a94264111cf01dc72c7ce147822815ad132671c15c9691c15c0a8857039e0568ed457091c82f1c14a36d3b05530c40eeb0751d34e81547ce3e882280c20632541f047426eb40120b0bdc6fe2540a48d86f3b1dc8680dd23b515c02b415451b35d81c0dd6d47,0x10c5946cd102880c086240f651b1da81dd238901149133412607d28d81dc312d211da946c76a0776908a201263b505502a812629e40e0ed415418903e81ec302901416146c5220711440f08dd23b504323bd0586be049a3bc73e51b3828625a903c203e824030282c,0x10552d0123651b5a028e95e851b401146c5321731d0946d680a3a3592d01c941a251d1bf90584ce044862415a4d728d9ba4a360905a028e921208e28d8a7d6807ce14f81cc0e46b248e2404dd22880c086240f651b61a86240ee28803e81ddc94a3a37f02410584d7] (by decide +kernel) hn hp ⟨p104 hn hp,trivial⟩
def s106 : State := ⟨[222,209,238,169,204,203,190,165,229,248,261,278],0x880000402308005880c29c10b2d0bf1884e6bbbfd43dede4f02d9b2dc3609a50d7c2903070140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p106 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s106.OK f) :=
  refuteChunk s106 [s105] [0x10451bac76cb404063464544b4004528ec0ee51b696017c0e84cd0d81ba0126079151135cdc229e68628e905882c1db068877c6ba03f0ed8dec1a028d9edc0f2077374247053cd0c51d2471058a0803a1b4c0e86e80d80ed877c2a20d70ef835451b3e724290224f9,0x104206c1c7807e1512470d7c3b57acb92c1163b159538f563a41151da471c9408e41623e00e4b4051d022d058a3b0d10229c9482c04738f10185aa25fad00d7c08a03910456546fe725a3e08223b95a012d41163b94020e58dfc0846948ee4544a3b15c0a883106be,0x105682a95fc6fe0caa3a05648010c90620154b2625c1fc503829f696a044dfaa3b9c42ccc5823b61df0b04a3607250981e4dd26e11cfaccc3641b00c6b4e5a580770390ed8d2c7f13758a7c0ec6e1696135c7921821d30ed451a1780421f380f8c3e0d80ee477cd28,0x82b415407426382a8120d4704893345822c105682a92140792668ac8ff22c10390ac815a0aa6a41f391888fc68e2cd41542a216202a80a2d4847e3484f9c4c74851b8877c1aa59524712142a26960b105301a21db2ca815a7f137e93485642c1] (by decide +kernel) hn hp ⟨p105 hn hp,trivial⟩
def s107 : State := ⟨[240,209,238,169,204,203,190,165,229,248,261,278],0x880000402308001880da9c00b6d437988deabebfd67dede4e02d1f2dc3609a50d7c2802074140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p107 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s107.OK f) :=
  refuteChunk s107 [] [0x159b17b964c3ad40e1c14a120ad27fa8c4d9807c0c41bdcd866b72e11b9099c3b45a0132476a08b1e4a8c453e91c3619ba4d8690a2898a7da4e80c0c40240dd63b5362acd91c61aa37b9b6968008b1da928c99229f289acd966c5130459af832a3c951893fc9f2411,0x1055144d6663be1da86a9238b3669da87076a513048247166cd3b416238c76a92d4852cd8bdc2960482470a120ad27f975147480c26b86c0326d4740e20b0784705055144c77c80c0d10640a2608b1daacd9a909e725a81704ce29f0498ed5a9082c5950a7c0ecd3a,0x10553d54fe239b255a429a8607e6a38a7c35082c570a424fe21aa4850f24dfa9eb3f89bf52140ad40e02a8a3a70503f135c53eb101df06a8d6439a13f2800fe290905682a87926fd518b51ce0ad321351adc7282b80d92c803607050ca20b0dd218c40612514743c2,0xa00523891c05682a81a44f97231b2015a0aa4809bf42f20793f89338dfa0ad] (by decide +kernel) hn hp trivial
def s108 : State := ⟨[222,212,238,169,204,203,190,165,229,248,261,278],0x880000402301005880c0dc10b250bf198cc4fbbfd63fefe6fc059b25cb409e50d5c0d03070140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p108 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s108.OK f) :=
  refuteChunk s108 [] [0x10c51fe40886c214928c564c08404535205885080d01c203284ba1561bacb885be0488609206d4845d14205447086a40244e100912eb200967c3c21db2cf9a904d703f34b9a7e5aa1e1287073c6cc6a427689880891e10ed9a909122e4135c1082b21562070a364f9,0x139230605443b851d1420b948140c10f08728a3a384175944c3c20d720713d81a814f931032818a51302b124ed482841aec11429f25fa82832a6e4045022497e6de0c52070fe4a0a1561b901140890420ab0e106fa15c022811250849393118662b204235210226ec,0x10458ee47681a826b8ed03602a2048a0245703b63e728705707054891338d7c2ac2668ac810818828daca00e43b02ee0ed457091c0390ed4750b260bd1b30344b0f1d486c89ae5d43e72470b844ce1ca05d87923b428d86a057081c0451338b84a1c40e0f2453e411,0x16a4146d84c9f41cf39313c0802151146c116d463f20209a8c0866a306641164bd1512470bac1901df28e8e10f3b1dca8ec72c91c0c592fd0587ce366146c112a091dcb50c96a199045a8c454469d03a1b309ae3b40d80a88122a3b4089b9076c2b80ca9bace0aa3b,0x11e14141654d471591f3870c39648e1339038a266a423f105881405682a8f9c19904820081146eb3e706641144bf6a61af09882b20448ab1a90d4c0420a6415a4a80449b911f87fa2671f3946208948db4ecff44c405524710386ec0d006507701b040e02a80e0705,0x4f9c4ce47e24051f87c637202241206e45051751a9851b] (by decide +kernel) hn hp trivial
def s109 : State := ⟨[249,212,238,169,204,203,190,165,229,248,261,278],0x880000402301003a80c0dc00f25037399cc4fbbfde7defe6fc051ba58be09e50ddc0c02070160620201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p109 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s109.OK f) :=
  refuteChunk s109 [] [0x148e146d0380aa5998e95a646eb26728c4a360ad2dd82b1ea26ec35d9338104b3e40e309cdd8082374a050752f5137b8ae0dd835125c0ae0dd23ad1d4acf946291c40a146c53e6f2045207053e3a404816d89883c11488ae02f45c214e8ab03183b5406146ca10411,0x13790b10fb22c469d8b11a905c703f348453e7d940e0680588d4803f351d46251b4060631206b334061f4493c8fa15f0ee966651b16202a965681c5958ed501818c0c4240d66680c1e0b0f51f42be1dd02a9a904f93629bdc77c6ec5188eda2ca3ba0550ed567c082,0x182e0129656d2314f8af89a2a132661c211f42be1e1348c57c0aa14f824520207e47d0ea09a207e1d406c142607c47d02a831881c50981f8544a2603f0f08de40ac40e13a944c1b0055133012270840e06510284cd40201f94762a240a13a812251b408b521a900ad,0x1382822cdee3ba3653d44d76d231e10a7ce1051b03f0ae053e08b58e86c16663a80450ee05442a21e12c4105851b40e1aec32aa3b1dc8ed4a366f21da8ab10384f91548ed5476d480bda071a8e18a40a1b5924e7080d81c209ca0aa620acccd64d1458824709d481c,0x10cc946c104a3b384175034482c61a82458363b9044824453a2ac69486350222a20d820b183a29f51da49d84e3b50cc935d67c3be0c91c2010481c26b86503283c21e106500fc70836d024502281126b9420a0608e264a00899a07e25fb5218820aa6991b58e0a6eb,0x547651b26bacf967c81c0ca02a92024b314f933587a82c] (by decide +kernel) hn hp trivial
def s110 : State := ⟨[212,238,169,204,203,190,165,229,248,261,278],0x880000402301001880c0dc00b25037198cc0fabfd63defe6fc051b258b409e50d5c0c02070140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p110 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s110.OK f) :=
  refuteChunk s110 [s108,s109] [0x13660ac8108b401da9af876ad4304228c43185c22df13383406e42df0ae011c4ce0d91bac99c90925a9b856804c91da822cdb429d04502256803c951886a124e5c737ba0312240845188ed01140912691bdc99c3b42e11338768b0f518863079229f20894227102fb,0x136d8e51656d4c48e20707846c91d68ae103808b416289815a19415906801204d71e1207078419405682a853e4112ea0689058b400449b3102209151d1bac318d36044a04566c3c91dc8a8877228e48e2c814768114161348dc23b537b9b845404ce15c2cf8dee6cc,0x15139338dbc0ad582b0f96406de6a334e43180ac0550228b94a3a04820311f84d725a2cf89688fc47e02b0154b2048e0ee91ccb076a30ae11f86cc056a3f0154e4e36f2070dd839413facacd982b82da8e509882b240a34d09882b851d34d162a91c0d82470ff4194,0x1148310052018c0d902a9238a311df1b30dd23be05502a8d986e9055063077408404806804fc16c68e2cd96408fc375b4d8d98b064e423e11f8d4837596f899c1a004828c5224a273759338dd86c804806c9a58d360cc935c9748e537592a0dd6d3b1ca0ae1c801b2,0x115624701543b2055021810881c2d5131010808e151135d64091c15928ed058a3a38406481141940550ed896a3a90552c8015408640e2870f9c2a25130f09a90c3c25d023854491c3fd0ee85648e12d52c812383c241628e8e10d4326b92d4f9291c1df02b01543a9,0x12840f089d41a272713107842a20488630b48a0a1e48f25a8e0424938b11a90b2b2752d00d78a3a2d502120a8c1a3840a65c640906991c21004b3636d0ec85642a959b0f2477209128420b09d43c21df065035c3a404813a902851b9c482a832418c361821076ca3a,0x5a902c4] (by decide +kernel) hn hp ⟨p108 hn hp,p109 hn hp,trivial⟩
def s111 : State := ⟨[209,238,169,204,203,190,165,229,248,261,278],0x880000402308001880c29c00b2d0371884e2babfd43dede4e02d1b2d83609a50d7c2802070140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p111 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s111.OK f) :=
  refuteChunk s111 [s106,s107] [0x137b140d0224ef37e93fc5883c9518940d44e3c937ea8c50584c9513a89d0284c936f0ed4d986cc048022547408651d1b3073617b6a38240e0b05e1e10a2030e6f70388f091dec046960a7878417b6a382402f2c400bb9b3076ae4c289acd9a9050327f90467102fb,0x11d08a7cd6491b1d485a00c89094163530a363c22671bf49de51d59401f80f207147c2c3dc784f55959338dd04ea28e9ba0154e4a59b13d50584e640a1b895de2c41d48ef9c7891c208acad66c5c20ca01902f64114f5b4853a082c28d8b110388112779bf41a5389,0x140e13a858882c37b02a899c81c37b13bd66c4f527302a85888f81da9b907843b5049acd8dee1aa1e113bd2021aa0c806a87844ef1df0ed8dfaa131e48a28dfa1a21e08a642f4091272a0b0a3651b1db34d8dae51b1e48a7c3443be59a8e7453e1aa37ea071a6805e,0x137e81f053e0ad04893fc9ca4ff0553928bdca3a416310035492d160a4b4dee6e90568f249a43c97aa8a7c0ecd20048b1003541a00d50a64dd04e6277946cdec4ef3720241a34d48518ad01476b4014cacd905851b6200a7c8224d759b06c0a362a204893a81a45e8,0x115f01c8dd07c002f135c79229f5932424d643c97acb521a26a3a16206801223c114c85e81224e62751b90114b3627fb5216806fd] (by decide +kernel) hn hp ⟨p106 hn hp,p107 hn hp,trivial⟩
def s112 : State := ⟨[207,238,169,204,203,190,165,229,248,261,278],0x880000402320001880c89c00b250373884cababfd53dec66e0171b25c3429a51ddc8802070140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p112 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s112.OK f) :=
  refuteChunk s112 [s102] [0x13740ed40f4b2a1560ef85826fe493aca8b8e08282b9f845323a120a8ab20bc1957aa82440fc51b20ab5056803be1df0b043602990d5024c1226e428dacf905851b7aa9b8482a2a23820ef8310077492246cdec2c11dc9bd92482b81dc8ee47722a2048834a7104f9,0x120a92e11960ad20a8ed4e3b05e69f1c200fc0aa28d86c05fc41550e1b7882a07b1e102b505851b1e1105497029203a2ccca363b925e90554743c217f1c201a43be37ba49c104b2a041415c51a9271d086545822be0d82d000eef5961f20316803be1df0b04360299,0x158a1bf9a8c6e91da946c82a71d3840f0853e4c4366203165481c04301f8dd24b869c946c97a41528da0316804b828d90547723c205686556541895a0351ce104157a30ed56206e228da3f14103b147e1fc8db629236d85b9a26b1036d96d0a36d2d20a92e015b05e,0x103c82a8dec4153820f08e103c216202a987e1990411bd8e080aa03f1c581546f620a83401a4b1403f1bf8784b351ce9bdc7843b903f0a7d0587051dc8f08154415068284877207b380a0b0dfc6de4161ba476a51b20aa8e882a06b6a334e492c3b569f23ccdd2d0d,0x22c10551bd87729243f08ee453a18d] (by decide +kernel) hn hp ⟨p102 hn hp,trivial⟩
def s113 : State := ⟨[206,238,169,204,203,190,165,229,248,261,278],0x880000402340001880d09c00b650375884d0bebfdc7def25e0059b6593409a50d5d0802070140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p113 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s113.OK f) :=
  refuteChunk s113 [s101] [0x138b10445f681c0c92cf899c1aa14f9c1077c4d20c601f81140ac0552008774b33266249c1547cc14f8ea40fc9273822cf967c92761982b415470428d8b1096a07e0d52cf8e083be374133076ab3e595a49d6560aa1620bf8e3a6fd15606c8122b3e38b0bf81a00cf,0x1045247075281c40e0648d908f80460f0477c2c459f249c0ea19937628c41543ba1daacf8104b3e7259c21882d323759b5815a0aa2088ed546229f408946d880b2b40a2045a86b3e04206c01543c90d42cad24e3ba0c9064103818c6a19325a860890420689058811,0x15a00ed835c1a20d01c20a362fb2089bf455809040e2cf96661990d120b102271605506547823b959982414260480c905ec0f2c3f69f8e3c350d3f3698a7c99829f048a49c55841140e068032505b1dab520558a1736d20b0fe20aa40e2ccda764972e20ae032008c,0xce2102219236b12d566d05e3e717509ae07e28da0443241920420a7c324d4847d20440fc2fb39234fc7321a2595a49cdac70814f8ed853e82c6a4249d02251b1db20703503c95900a8924e81c] (by decide +kernel) hn hp ⟨p101 hn hp,trivial⟩
def s114 : State := ⟨[247,207,240,169,204,203,190,165,229,248,261,278],0x880000402320001aa0d8b500be843e1a89ca7affcfcdad66a0171b61c3c29a11fdc88020640c0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p114 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s114.OK f) :=
  refuteChunk s114 [] [0x103d1b880f20931620ef8320b360c906405880ad38e82b40fc1b059f013476a2a205506a89928e21c806aa0bc09303f06c80f207759b02b4e3a70828410103605b11d6901035c07e1510ee45440ad3842cf857040414e8ab03323b5493a8e853e1b01da8244a101e4,0x103d94207849fa48193489ac3c25180600582d4d2690ae167c3a403f06c81222c10d923301265a70bc8a8808a2c10d8012c0ec2c103f06c858207e0d901e852e4c78b21bc8154d430498244e109242ee06005820aa49686c1028b2b20610103540aa5068a6c0fc3be,0x15071c749a40aa1609338bd0d2751d2cf8e3ad2737993bd67c1b21d686641044ef14f89e01564b314f8a6c3604ce50a2cf8bdc508160a40c9acb3e05602a8bd09ec6a09bc80f44ce62006c87849241df142032450815c02b4582b4059f2cac9a41b238e9c58bdc6fa,0x127782b5a8cb3e269349cdac4ef26b02b41561b20ca8eb45583b869f06100fc2c103f01d85324ef0569359a8c4c8277acf94286f305681f89ac0ab59f2cacdacd242ea20089de18237602a876207937e81d8364d4d59f2cf852407a24b8b05a9ad2737482b14149f6,0x159f2cad2060ad0560b10de471d4891bad2006eb0568b11a9a6f62842cd96802c11d6824d6566ef0498eb4de40930489010582a3a1e11c741a0b3326b14207842c10ba133967c4d62840f089ac0ad1e135189a44ef2e42cf92061b2693935858207e03b1c2053e299,0x148916f80ee0ad59b1f4878429b] (by decide +kernel) hn hp trivial
def s115 : State := ⟨[271,207,240,169,204,203,190,165,229,248,261,278],0x8802204023200c9880da9440f626361d89cebaffcfddae26a01f1b61c3429a93ddc8802064040420281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p115 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s115.OK f) :=
  refuteChunk s115 [] [0x12671b6c32a6ca26706640fc4d236506080f482c1de1320e2c4f905682b1a9607b59f1c05a7c3b60d5024c7720930ca81e8e102ac055932432a07b056a03015a71603c9c1566cd4d14e8ab01226ca0d8024567cc271da8665a960ab1df1c5853a92704893e4e100d1,0x10cc81f80f44ef04728e83321910c69c15a963b1619b52c354b3037b8ed52480ac38e9f249263be3829bf412629b1dc9bc80fc07b156135835018e1459c58dfa2c10d52490e0a0913842cd8d3cb1f2e99c7499c71659f02ac12619925c824c33207e03d13bcba6199,0x16a6acf96281992e41c2077228b59b2c9565609325806a8e103be14d34d07187080498ef89a4b3e0560a7432ab3e0cc8654122a3a1c6024c3223b926906641263be160ac7d24e50803f01e984c7082671bf4354b252660ef81569e12e39bf83081aa0488208dc2091,0x13679335a9a093160933458209359f0f08e3a7163840ee4e3a1e46879bf4772093049b4f899228b0d40244e100ad3779bc8510c1d37b079055829a37b0b040f20910cc9c7566c3b938e87909d41a66a59bd8772d0f03c86a012270805686b812619503c9324e3ab36,0x5a26b3e20a10322c2e3d0ca9b585361776a681edc5ed4b59f0ed499a6f70f202ad6561990d9133477c2c10558ed41564be1e106545824cd1df0791a9a6fe6a59c74dc43be048c1449a2b3e49382acde44cd1609b3c77cd270f234e8de44142062cf8fb41e4] (by decide +kernel) hn hp trivial
def s116 : State := ⟨[275,207,240,169,204,203,190,165,229,248,261,278],0x8a200041232c801882d8d440b606379889dabaffcdfdac26a0179b61c3429a19fdc8802264040420209090000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p116 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s116.OK f) :=
  refuteChunk s116 [] [0x10c33d080fc0aa2ea0ed81583b6160aca8a106d41d68b05654b2a16082b0154c3450013bd8683901c402a9654f4214f81f876a07e26492e587c04a03f13247107c87a12cc077cb3e03d9c214383b915102b49f24b515613249701b003f0a89680d410488ee4e100d2,0x159b2cf942e4f9056b0cd87c0aa2778a2c7726f61df142166c4c91df174c94c0934799b0c332b0a471824c77271d6939bf89def4226489c0a103b67a1024d868b1f60e0a8812627a5980b043546fe1491b0c1265081db0b041584d21d92c7c7640ac0c20ec8582b1f,0x11d90ae05703be1500ee4dfcb3659820b14608e30caaccd018d4151d0ee41222c10550a88e3a0ab0d5174c77c19103cacf8e3a9092778ee476c6fe27c8b112485084849c149f20aa15105358523b90d502a8dee9096938ea4a10d2c36181dd21250859b13e41543b5,0x10cc94207844044062cd56569271dcb4349920aa687bd0815407959b1c20dde29f2e99bbc5443b903ca49cdec07b1511bf4772b3e3840ef83c817b25e8a5924e0792842caca100ac056249d67c92727ca45415a4ea05517b80fc07b1dc92ac3323b915c0ab053a199,0x43c85b605586380ee3c220414201a0b3e1df02b4e105080d501dc1586f659a9bd80fc92703e92e10183b94798ee43326e103f2ca91c63b90498244a10d345a02cac7724ef4719bbc0fc09103b8ed47526ef] (by decide +kernel) hn hp trivial
def s117 : State := ⟨[223,207,240,169,204,203,190,165,229,248,261,278],0x880000402320003880d89408b60636188bca3effc54fac66f4979b61c3629a11ddc8882864040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p117 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s117.OK f) :=
  refuteChunk s117 [] [0x12840a7c9746fd14f82452009122df346c12207e50935300f46d615606a11f86eb1d48ef90289120f2205125a900056824cb8e4d21d2b4fcdde29f14f866499209303c81dca109122649b912244c937207903c86eb2840ed8bb84b56a6accc3c8d4d28402b45884f9,0x169982096543c21518e8432a92703f3519680b400d82c95018b2b0f22d0077c2996a686c0fd83c225c1bbda824046a3024c5821b003e85ecdd03be16086a8582079377824d66a0911da86080fc5be264a448dc8b200cab51c0fc91237207903c86e42841bf4a10093,0x13678ed499a2c116081f476a0936a68f081563c2518173497c2c137406c85880ab26b1b3c76a4d61df2bf832ad46588135876a4ce4060eb41542c42020790ba63c21608ef96801b237b9ba45828fc0f21fb01049271562ca91f8082493971c77c7e1699abf85702b8,0x14f405d053c0ad3792cf81563ad0498f085102c115c06c81564d659f203075a7ec1da82b41565e81da8a79c4e1990b328500f6d46055b53409a2c11e102acde4afe0ca8ed477c3be16082a967cd3259f1bc90042c14060eb43642c4055935880829b0ca9bdcdd23be,0xa42566c4d62638b1015a4cd0d90ae167c7f24818b0415a0ab3790b0499a3c2] (by decide +kernel) hn hp trivial
def s118 : State := ⟨[125,136,214,223,240,169,204,203,190,165,229,248,261,278],0x80100000208c0008412b01403886d8d488b60e375c8bc87effcf4faee4f7179be5db60da10d5d09c28e4042620301412c81109200c04⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p118 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s118.OK f) :=
  refuteChunk s118 [] [0x159b02b43643c159f09f472a6eb6961b2966c1b21da8ae14623b51564138d866cc47e1461a581990d916f966cb0f2671ba1660b3056f86654627ce82f13383320914061b0da98b260d30e74126d2c048c1783501a659016f899c4ce6948224332d4c04894609fe508,0x16a69ba1a9ac3461413d5a9a8e31de2ccd1de268696238d1de4a6696279d8686cc264a3855d8c3048e0ef01163b50550688340d36289acf8112d363ea34616503b047e0e51a668e10480240a26089264b4715d86cc59f1f387284ce0498e11838d486201461018d2c,0x22be2731ba0b9029e1da8b05a9a0ad056023cba808f14f1bbd4626ef6a6a38d6609f53f89bbd850d416960f24a265090553535a9009382f01902f082c3742cd91c67ec14f34b8dd05d40d50ea5a9a09369b2cd87823a9056b4d85886e8] (by decide +kernel) hn hp trivial
def s119 : State := ⟨[146,214,223,240,169,204,203,190,165,229,248,261,278],0x40000880100402340407880d99418b606361cdbc87effcf4fbee4f7179ba1c360da11d5d8982864070460209010100080004000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p119 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s119.OK f) :=
  refuteChunk s119 [] [0x1471aca83643ad47193e62c2292595a38e2cad4628c2cd8e0a8d41432ba5612705138a851a863ad27c92c0154b2a4718ed587ec332d6824cdfa29f3f94138d78d473749ba0b544ef59b0a783601aa5883d501266c31d50a64154b3658f9325a523ad2779c15212513,0x114f86352120ad4801bdda9a909056b4a47522c448e024c5883c96a689d87526f7160824c53e0ad595459053e3c93f11bf40eea136879bdcb628f713c85bc536b3e14facd853e2990569421a8e6c337e8b04158d4d3e302b1a8ed3a5980a7c5320ad28413d5a660aa,0x137bbd4c15a0776a68b042de09359b3d4c15a90069393bcdee07037482b60ae29927cb4b163a2c12779bddea60ad03bb535a5a9093f8a38cd8639a1468a118686d62e401f93f23a903bb0a05827f20392c40fe43c9694a3dcdac7056a682b5426d2c160a424fe23c9,0x1518acd9a4029f59b285015a50827fa84c0f4d2703f01e49de3b5595349d3a629e1e48ed5a4e6e959b2424fe24ef0498a7cdfa4ef1c606a987c7055980ef8582d3b5903d4c15a90069393bcdeeb360568ea45820ad7a99f88dfab360568a649f26e803f30a05824ef,0x159513bd462b3659b0e845266da1e4acd81266c328435012123c9277bd08e0aa311df1ba166c7f2382b50015a909] (by decide +kernel) hn hp trivial
def s120 : State := ⟨[212,250,223,240,169,204,203,190,165,229,248,261,278],0x88000040230100b880d8d40bb71637999bda7effcc7fefe6fc079b61cb709e10d5c0c82864050520201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p120 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s120.OK f) :=
  refuteChunk s120 [] [0x10448ae02f81994fb0ac9224e3e0d805e07923b5048aca01122b84890ed099cb400488ed034c91235901c8d94b4004823f0b7c4ce489280036480c5981bdc3502b80d93495a16b301590f24dd215a0d90ee9640a0059f0ac9a8c6f71e4acd87923b50d90245474508,0x12561324570b301591c156602b80d906c0b900841da247072829f04502b56601a80ca0ae05641b20d702b4154a3a3760f25a8c2b259f0ef8364d463ed064010891225f0f0924e1b014cb0983088fa0d80a64dee3b5048a898fc23c11daac81a583c925834a52005aa,0x10d8285015a15e0ca01f8122900042135c15a0aa6a40ec053e0aa1da2c2835029f0ca28990185d047c12e87700aa5998ed1a583b4048ac28768195048933855880c2df133967c0897120e50b7c1a071828292249004063521a90a2713806c8112d3947b933815a166,0x10d406801220901591339a90d3968792b0532b360488ee87422b2382b43c91215a2648ae03641b059b20312382b8264b4e4e0a29f056acac350194159135c1220ad05528e85707da4800ae05642b204302a8d983c2505024501829f03f09cc56429948e30fda8ca31,0x104882a853ed46364865015429904886c01541a85130ac89501a859b06a03280aa51d349476c3c20568a7c7840906a30f085321b0382865123829f056865078419405682a9a90b0a14c8244e0a0aa0d42899a520ad59f0ab01581b26948ac82c40aa048abb03329ec,0x23b61590a80122d291549c14e0a2b225406c0d92194] (by decide +kernel) hn hp trivial
def s121 : State := ⟨[212,258,223,240,169,204,203,190,165,229,248,261,278],0x8800004023890038c0dbd50cb69636198bee7effc57fede7fc179b21cb60de10d5c4c82864040521201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p121 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s121.OK f) :=
  refuteChunk s121 [] [0x12672c3e2ca07637bad0099229f1ce1338dee3c91dab0a07844ce3f49fe8d9a4b803f16f876c3b5048a00894e29f2e81bdc7846f71da8ae144c3be3708a7c7924b56948ac96804c91e486c8122a3a0cc9fb07846f737bacd4d9a8ea1e486c875a4ce15c2449462508,0x10d80244792a1348917083320890d924489926e90d90eb4564b254062d000e41b21da86c00ea09115c23b857080c2670244dee1b003a8244570d4669c96f8570912267203057027a0c412d522429e04820311dc2b86990228b6c7ec599a4489505c23720631a98090,0x13790ed50184ce03a8a7cb846d11daa03032a3a46a60e2071abf41c681f966007d48a8a7455807e1ca862581a091619ac4076a6f25928a745583b56a0822499cd43694932412219914eac1899a4b96a624481222ac2668a7c7843b414f86a124ea3a14fa030faa6bc,0x115616f8570089699205099c6de056a39831808605524481546e959f2c40972c3f3660ee8d766e947e1bdd1f80aa36f205053e29d1e0a49c99af4058823681226d11560a1453e3c11daa49c53aa0047101c43606bc1da824433207d47881f4da2a261e09339a982a3,0x159f0209a6c91c0d930996408f80421310dee08426481f1a864b959306311f80915951bb07700aa0d10e90b4c0735882050122d361da2c8099c1a825c8ed099c3b40488224728d362df244856409169b34e5a646c869b13387604d204492e8d5c08a6991b2011228e,0x24c40561338d983ba0551aeda526e9] (by decide +kernel) hn hp trivial
def s122 : State := ⟨[220,258,223,240,169,204,203,190,165,229,248,261,278],0x8800004023880138c0db944db6863e999bee7effc54ffde5f517db21c760da10d5c4c86864040521201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p122 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s122.OK f) :=
  refuteChunk s122 [] [0x11dc01c4db43b514f0b0520007156f9e800d46e2374174c53206b59512b0582814236a3dd83839059f3d08dd22936a30611a72d2d264aca9656b1014c9bb167cb10374a79c53ec318b28eb45703b827cc1380c8a1c61e2031a5b165038a4000ecb362f402b5a9a4f5,0x114f01c8dd80864060f249de2c151d01c564c91237e8a2d1a20500b1824c0b00553e4132490cc014e8127967c2797a12cd89506ec13cacd87704ef05696b07924e00c64584a126d613281c40fc3905050608b84d1a1e48b047180750390ed41262c18b0a89cdac508,0x10560ed92243c91623535a6c6d469b0f241263be6a682b0a104e650a1bbc9883ad0340eb54289000d82cd94289000552ca8f9cbf224f2c980d206882f1ba520027969b1b880e20aa48006c10287fa0431ac00b0276049a89cdac4e014f01c91c64e04061381a683c9,0x24ce1d834d92386e91d806c9a38a00374acd987e6bb69928700c838848e23e0da83a96a324711f06e869982ac7923c20498b10fe2d4d48e1b507521b21620f0858891c] (by decide +kernel) hn hp trivial
def s123 : State := ⟨[246,223,240,169,204,203,190,165,229,248,261,278],0x880000402300003888d8d448b7063638cbdcbeffc64ffce5f4079b21c7609a10d5c0882864141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p123 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s123.OK f) :=
  refuteChunk s123 [] [0x13749b081220aa1492bfc0cad4740e01c47486c20433519a724c96139aec53e6e20432cf903808b5881aec57029f055459410c084056a4707529f615616f83326ec2f402b09923be6868e40526b1036b02b142829b0d50b04126b2b0561b5899281427cb5343c851d,0x148e0ee8d9a82c25eb47c7926e8160a470ba63904969ac0dd217703cb0f1058b3637ea4722c20751c805dc7920ad05582a80f20aa36f30f567c3a42d685dc1543906a38a4c15a09137485dc154d4725602b4dbc6e93748a7d6406e914f8a4cdd3161056ab841561b0,0x1270170879209350a1b901566e915906c8dc406b7231b911d51614f60a6587a2c105682ac2ee0790393095a723c92701bb00e49001e49bf477c6e803916f89c01b214d81302ee09304889942ee07e1c81b85a34b3e14d93807922c16a33469a8eb3637e938015a0ab,0x137ea4487927f14f009f96208f38b2814967cb103760a649de81c056ac800e2188270351876ce4e14f8218dd91651d08e40792d2727034a4d604b80c40240d6009302c01484ecb3e693938015a0ab0d9285051e3c9364024c7923be40e2cf89c0c040431b5cff42c1,0x10448a20b9a19537206a89de3be14d81c89c03a171a8a6cdd0d2714d938079207236b8e84dd06ec1e493bc5827f12f71b5c2ea29b36b9ba0582b1035d8ae16566d70b9b0f474281c4061aed8660520b7acf857029f14c93bd67c07302901604ec7e22670a6da8e175,0x11db02ac1544f905528500b40891e4824c7524ce1df45949c03be3760b10588d1f0320f262c86ec0b701889ac4b01e112a058816427302b0fe304e59041383106ec79c92507423c93f8acd44f2d271ceb8805044ef2701339a7f05e4892c985100931e49fc4dfa6ef,0x477c2c428983343c87e91dd0f252380aa2778334582f4f] (by decide +kernel) hn hp trivial
def s124 : State := ⟨[214,223,240,169,204,203,190,165,229,248,261,278],0x880000402300403880d89408b606361c8bc87effcf4faee4f5179b21c360da10d5d0982864040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p124 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s124.OK f) :=
  refuteChunk s124 [s118,s119] [0x137417216801aa1440e8c120d416029bb1a8eb3b59b1421a9a4e526b824c122d482e401dc582d4d05681dc0e23a357206807686d704982b4a100ac5099ba09ea6c3284b48472827f0481ab96660936a0acd940009069982b4dc809004981dcd86508518ce21224a3a,0x1406128cba825314f05dc9465d459b0ef1a90c3d368b0a10184a32e102b41545182673521a4ad336929394792d4c481a3e1a664f547c13950385c840602a876ad3937202a8dfa0902841bf5a4ad4704814203540932842ccda181813441bf4d864f505601dd018d0d,0x1145acd4a3006f05682a82f0064056b4a4dd00aa0350f05a6c28e59b2031a6649e3662cd8dc20aa82a0e71634d481da93a9a98b2827502a89d4d4c47e236105819127c93d41544ff2e401c81546cc0bb89f4154071825b52164cb3537093e4792d333660d28b62b14,0x11de13e41546e94849426712d3427ca8c49de49e2e402a963418928c2cd890e0380388a482ee1870551fb0b8407727cc5900e07ec2e406254267f127f93e415a0aa40e0e3da860aa038c12d64cd4859a9b849f31616a1a84c7927ec0550f2503880c27c8ed473a395,0x29271d6a0514269272f102b415ac300c72454a1018a6a693d47704c42668ee03140ad26701c876a7ec14fac3cdb63b515c2424fd80761da9fb0da829f15c1fb0da86d41da8ae053e199484a8c4a10d334062368b5e5181dab09ca306ec] (by decide +kernel) hn hp ⟨p118 hn hp,p119 hn hp,trivial⟩
def s125 : State := ⟨[258,223,240,169,204,203,190,165,229,248,261,278],0x8800004023880038c0db940cb68636198bee7effc54fece5f4179b21c360da10d5c4882864040521201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p125 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s125.OK f) :=
  refuteChunk s125 [s121,s122] [0x11e49381a8629b1e4b8f87822ac1d4b4d92243be1e48ef9654a1c1e4a44966c3be1e0823c752a305180ef9a90d431d48225a521993f61b314248ea0ccb469a528e2612824da5ab3659002443324b914702187520646948664126d4d6a18ef9460d4828414749fe1e4,0x147186a96606c304894203324945a01ba0b549f4277b06d850e3e1dac1789de5b62c604c1a4e3b50c20e4166cb2b3f60f049ded4060f23f09de3a9267024563e3a92670244dde3b2264ad00dd05aa4fa27402ecafe1d49ba0520b365901fb03549125188e4032a29b,0x12ee352099c3bc2730f09238d3624b1b84792d291e093bc582d4d05624707920901df02ad24ed331de2cd966c0ab1622cac1567ec1df0b1166c3be0560640a10a271e497509ca1a60482cc09923940481bf5028a304890245660b251469b30f9cd3b0d527d0d787ec,0x151817a16662c447d0f087842c11dd02b01263a925a34b4deeb300d528c077ca302f435213ec9c63ed1b592062c159b1bdd83839037bacd8daca1c05682b1426a304969b0c15a6c3375a3dc5885132f428c419b3899c428c078491227c8f245884e66a68245200508,0x2b3637b9358dd63be] (by decide +kernel) hn hp ⟨p121 hn hp,p122 hn hp,trivial⟩
def s126 : State := ⟨[221,208,227,240,169,204,203,190,165,229,248,261,278],0x880000402310009a80dc9420b7243f3989fcfaffd7dffce5fe2f3b31d3ca9a14d5c4a0a0e4040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p126 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s126.OK f) :=
  refuteChunk s126 [] [0x115c1c2182009327328e9a90b2636b13349cc4ba1dc02b01542b23843519a721aa595b518e100930c60ec56146c23760a8d64007c0d906c1474d1436b129c76c1aa69db50c7727086a1823c558a3a3841bf4e3a3b14009b585581b236b0ab03641aa055a471a9a404,0x10c80244dac1aa160b4ec71e07769686a96567080558240320c3525593983541ae25d41783546d60561c209cc0aa6948664974d360550ab09cc3bc69a343da1e1b00d801f897407969c93980fc4a612d06c8d5459927006a1a901b003f1b240eaf442533505a68d4b,0x169b24707624ba2730b0412691c6a424701260ab59586c10028146a6b471a6c71d3840ec52387f96a31c2012618c1d8ac80d844c838e9a78f726bb0cc971c0f81b20d828e9a766d62560ed9a76d431dc9c21a862820c981f0dbc6fd51d1c20dfa71d1d89fe544c1a8,0x138434ed66cd2936b34ecff20ac048a490dac0ac15606a81564cd3840245460708055a4710025be36f0ab0570d3e2731334564a3a51d13989c018c37ea004e103901db34ed2144a71db06a9a768e66988ee49cc4ba0d50ef89921aa05602acdd24cd1d8b4d9238199,0x13841335a8691c3fca8c07203b669d92b076cd3b6988ee4e107f94e80a3431807540a1c20dfaa30] (by decide +kernel) hn hp trivial
def s127 : State := ⟨[242,95,220,227,240,169,204,203,190,165,229,248,261,278],0x200000000800000200aa000048a302011a80de9440f6273cb99bee3affd6cdfde5f7153f21d742ba14d5c0c0e0e5050420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p127 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s127.OK f) :=
  refuteChunk s127 [] [0x10c11c2077cd203610e900d44f937481a89f26e958812313e03a90d92c409de2c10498f2450c093035ac158822c127c8ea5a8cd3905697a1a8c08a599a470e105be0478ac81122ac6a3022410c7086a306483147082f41bb0dc86d7376139415a91c37ea00499ca14,0x1149a004bd0d1a367938163a07368d34b54102931c81b5c5640ad376139566c6fd69d01f9880b2b59593be2c207e264b46815671d38406c9a583a91562cace1009125806653e018438eacad66c6fd37485f03087081608a6c7840aa1609b912380ab40093e566c184,0x47203882674595a8cd3938e9c21a8c4ce3841338b581aa715349451c6de1e486a8dc84ef1c61bf477cd391d80ac815ad202671c21a40708] (by decide +kernel) hn hp trivial
def s128 : State := ⟨[95,220,227,240,169,204,203,190,165,229,248,261,278],0x2000000008000002008a000048a302011a80da9440b6243cb999ee3affd6cdfde5f3153f21c742ba10d5c0c0e0e4040420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p128 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s128.OK f) :=
  refuteChunk s128 [s127] [0x114cbd4d24809314da8503080aa59b285015a2990551af87522900d802b5a6c47d23c28e8e10d2c5a02330d762a204734b165492d3762008dd80ad0552471680d2c14f9c21680d1236a0a649cc0aa15c24b43181b20568219a722b8043021144ca143841020a10404,0x11c80da815a18438ebcd495829b049acade6aa14696132477270838402b0dd84ba2f40ee8098a144968e4100271d160824d6560ac36b13250284f99c434a566c91c4850ef81588010d924292381b204313383640ad50034b519a90a1510219ea01991560239474708,0x148e06c815aa121d21f19a5a8c404312f410c08225c0a8878491c36181e4e3ac3159f0e411ee17b38e86c03124ce696b4b167c1772d682a815a2936a59c754291658272ca82ee2936a5ac4015a1b048e34a45448b305502b430871d8b28ed9e6a29b595bcd54281aa,0x103a16e892e06b612bd006d4a140bb1701238b36595a839a863b96189ba5428b360569c20a1116159f200415a0ab15f05982c82c105682ace1091c4891bf477c0aa16086c923871d48e2070bd00ad48e1c20564c4161f82a92380ab40086c9214d4359f0ac810c4ce,0x125d34d92383b00d9283815a4e6252018074ab1d6962d0074905e2db28e9680a123db2d0074891c485023963a8e337481cc0e206d2d6b4a52483b105534b0720293149acd8940b2b0358ea40e85ba82f0184da206b1b528502ec5c048e30947528e303681ad8621b0,0x9c211ac3c214d82b40e20ab68e024c12280114c0f0815ab3e400a47123916159f247015a0ab4009c2058238461fa4b52386f64852780f70c276182ca90185e8620b0fc154d3659b02b100292d47c06c832618d69b34b07602b2] (by decide +kernel) hn hp ⟨p127 hn hp,trivial⟩
def s129 : State := ⟨[208,227,240,169,204,203,190,165,229,248,261,278],0x880000402310001a80dc9400b724353989ecfaffd7cdfce5f22d3b31c34a9a14d5c480a0e4040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p129 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s129.OK f) :=
  refuteChunk s129 [s126] [0x137b30fda6c80128402acd9e0ab68781f9a8c4e05959c74364d4314581f0dbc3b138e9fe41586fd367824da864b004981f9a8c4e0595b518e101b236f0244558af3049b0a5a243be1d4acd8e108010561bf5a9ac4161a9bd987ed3669b024cdfa71d40094208080d2,0x1595ac4052607e25312e9a9ad270d935191dc29b2670e9477c71d0561c20a101b248e13241583b820402b0e105082020f241567f90561bf5a6c6e9149024c974d4804982ad0024e0595a4912387080d530a450c4b01d886c877c2c1055a47012680137eb535654086,0x126482ace104f91d20244e104e01e134cce1091c0558b1076c2c13fcb53477480c03e16d9a6c3c9160b534158508273347120080136b2004dac1aa1df24701227082701334784a3a0d934cce10d4669c8b1076c4d26141c203042c405617a07701b22668f0988071d,0x19c406c81584f9160b50c364d414968b0541c6f625d02ac99cb2048e1bb07921b22e106c8e104ea1ca3d286d428d72385d966cd4626493e47925b637b02ada4c6f31d806c81561b2055a47053018c37b34cc1565c20d90ec16563b9] (by decide +kernel) hn hp ⟨p126 hn hp,trivial⟩
def s130 : State := ⟨[181,212,247,240,169,204,203,190,165,229,248,261,278],0x880080402301201aa0daf508be143c1a89ca7affcefdede6bf051bb1cbe0fe10f5c4cc20640c1c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p130 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s130.OK f) :=
  refuteChunk s130 [] [0x15958ac90126d159f0f24dee5c42e80ac924e091513174034cb402648f2476a5dc0d90f089a41a836192f87846c235dacf96602b258a86c87841b2044ac283643c946d2cc056480946d131053e8095929fb124e8090d901e80ec6e935e0ed476a1b26a58245474404,0x11560ed433209169a16d8b543c20d93448fd84ce3f616d8fd83b50d90af9002b204fb1ba52386bb044933944c7ce1592c28b848092d51349428c34374a7d8360091481a8983607ec267170877418c6a1a898dd21b240497083605b63f61bdc9920912db1fb0fd81b0,0x15002800b945be2670ac8792b3025f05f12245be2672004dc229750006c89726e114ea031ea05d471f06c81226f70d41bdcdee2b85900ac8364b1537bb504364809404acd87923b50d902454744d203e9fb07389271d88ab07620911518a6d4741b00d30f0876a4ab,0x1361a89899239015924481086e226212d562a8e62e123bc55829d48917091de2ac14ebd3c76a4ce1e105f166091250e0ac8558d41406202499cb2059f0ef8364d463ed23f09721940420a65614c3f61981f5ea09270d80a64da2b2b1da824544c7e459834e4d86b20,0x114e86549a43b4493a40d47429f40606c0762091493a40c3603b11591b283504a41d20e21a826c31da06a14381a61e113349528fa14f81c82b81b06a0a49c3606ca048b0a0ba0a3069f85f17f029e4011b0c7480904920ab165629d1e4acac76a09136d06501222ac,0x4dee4ce1dd06c8d98b3e592a4b49920846a186316341a8048b50c752d362df17405701b2489133853e29d15613485586e9] (by decide +kernel) hn hp trivial
def s131 : State := ⟨[221,214,247,240,169,204,203,190,165,229,248,261,278],0x880000402300409aa0d8b520be053e1e89da7affdfcdbfe6bf9f3b21d3c0da10f5d0b020640c0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p131 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s131.OK f) :=
  refuteChunk s131 [] [0x103dacd94746fe37eb01966c8f737e8ed83545be3e206240ee90050e1b9094e3c92d501f8fc505e7a10ef983cb204f1238c76a1aa3f61a84354a1369b0f25460924400b504dfc4e01e4a40c9980aa69b1bd8154927400b504588a261e48b0542880159b249ce4871d,0x169724003400913722470126d4d50e2005248d416a08b10e1029e262202474491c1e4acd877c6ca48aacd87922c448e0b054746da1dab0a0154f420d91bac154c340320a35a6607e375bd080f6d431620a7c0a436347b9bf415ad4361a02a877c9f60560a89a3807e,0xb52c1263a940092981263be47bb50da9a1841e48e4094cd130499f8894c29f1498ef91ee801375a025a4e6fe1e4b469002b3e056a025a4e0aa162247077c190] (by decide +kernel) hn hp trivial
def s132 : State := ⟨[242,220,247,240,169,204,203,190,165,229,248,261,278],0x880000402300011aa0dcb540fe073c9b99de7affcecdfde5e7151b21d7c09a14f5c0c060650d0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p132 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s132.OK f) :=
  refuteChunk s132 [] [0x10383878582b3637eb4712060ab16081e9c8c4e01df0b04fe4f503679acc53207e59f2cad66c6fd51d17b8fe418c2f4138015a07e14838789980847a835041087082702455a8cd3937216f8b7c1a62728681c707244819fb1a8cd464819709c705e81e11339428d4d,0x137b1b290022c169038a81146b06900a7852c4c969d013538c3b814f8a64108c1c3f60228bdcd2c59f13bd38cb2a384128052c07e59593bc15a0ab4719b4453e80927a93498807240d934b075a2ac6878210e104ab5958665206084400b5049f26ca82701c1a82a0e,0x136197a07846f20cc8ab09cc3b803b2024de4b332731bc8d8619040486540f47080c52cf8fe45ee26728016541880390610e480891561c20e107ec0ca8ec0b7c4ce4800f24e484ef37e8ef853e07e14c8b0586880137e9f88dac724056acd8dfa4e01d201c415a079,0x102c23000a4d2014f0a5853229e2671338126c1e1c80149ea63b8267024c53e2990d01fb03405ee6962cf8a104ef5959c21a4e4c7404acac9de0ad055b5056808e34048da9a6caff27a93487847240d901c9666bf20268b0412607e57d24243143aa269063072ca0e,0x103f2ca83101843923530752d4c03a2cd5a82d436a0b1003546e42648a78354b3e5998f04fd83943fc9bbce483be39202b5a4e3b003a8ea5a684d62518ec09c02be68d1fe55f46fd2701c9015a6f24710e900e26f605681f8d947f91608a7c15a0841d82300720364,0x2a3a1df1c90e2c9157a0a4701267ec1dc8b047844c40550ec167c3b027c86c03104ef6a0a850b7c7ec2e10e50e483be4ff933876aa1437901e876a19548a8b10a104f5404b49d474b30] (by decide +kernel) hn hp trivial
def s133 : State := ⟨[258,220,247,240,169,204,203,190,165,229,248,261,278],0x880000402388011ae0dbb545be843cbb99ee7effcfcdfde5e7155b21c7c0da10f5c4c060640c0d21201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p133 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s133.OK f) :=
  refuteChunk s133 [] [0x124d8e54708276471ac99680288368824c52cb3659582b5ea019526734c43320ad5a00e90bd027e13f024c11692d36881c5248f534719ba49920763840ac812208b3843470b4809337482b4da20ad1d89b4415a08b6948a78126b35406022c76a29f14b3534a104fa,0x140093245448091e12cd5a66b3536882a8dd84f913ca40036081436b02b5a9ad27404a40da1a9f546e17a10126f22d50210792b3648e05d80fc5c248aa025a66915056b50458892d1dabd4cdec07e696a030588809492127965416347193240ecf4259b1c2072a4a0,0x51c64cd14f82ad6568090d9350c0ec4e05000a7d8380ab03f13496563b6602a031a6c2c148e20241564e059586c90281b059b285122a0ab2779bf5a9a1b05052cd94280aa] (by decide +kernel) hn hp trivial
def s134 : State := ⟨[209,224,247,240,169,204,203,190,165,229,248,261,278],0x880000402308001aa0dab504beacbdda8dea7affdeddfde7a42d5f2dc3f09a10f7c28424640c0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p134 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s134.OK f) :=
  refuteChunk s134 [] [0x103106302f03c10d913a88181b07262788ba0d461609f39c7c3c22ee0ed89ca08c3618ac80ec0726a3acadc98b2b1e10ed9a66b200ca81d8bd00911593505a8e40c5a02cf89926c30ca8245a8eb30518132566c6f21da9b0c5648092688ae032ad4705535349ea404,0x103e02b4582b3e0d93101a9a18e6a31bd8bd0d4716202b567c7f226901dd414c3469d1fc89a46d150506c14146fe62034e966c7ec595b4cc77c2c1699824c5444c905513bc9ca3c91481c147743b91608ee836480926b8ac83644d11e082a85643940c60ee80ec287,0x10d01fc8bd04eb699a0243600ad50e1bc80ee8096a58ef9a666f6699b519238a260ca34ccdec5e250a1fb1868b3e3f60a7cdec0ad1e48ac9012d46055350544c0ad05534d0564d47599935d67c2ac0d906c0e0a2c13828ac94380845051bf8bd091c1da8b049d63be,0x16a313d58601b2270282015a0aa5958af83640ad61f13acff27ea2f42cd89de6f62f40b0477c6d140093bc3646f637b13a8fd85e80ca824cdece3d03881d9a8eb28049c17053e7e216097a015a4eb6a69f7052c0ad055024167c4f52f402b4dec3ba15f06c8dec4e5,0xb4f80eeb362f41fb185039f14f8655a76b3e03f06541260ad37b97a032ab3003e17a0122d476a38ec47380890422cac32a6d1] (by decide +kernel) hn hp trivial
def s135 : State := ⟨[258,221,228,247,240,169,204,203,190,165,229,248,261,278],0x880000402388009be0dbb524ff843e3f89fe7effcfdfffe5ee0f3f21d3c1da10f5c4a060640c0d21201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p135 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s135.OK f) :=
  refuteChunk s135 [] [0x16938f254383be1db06a93ec4e0263a004e109036a59fe895c0ad4049c20b58d31056ac15a967d21cd81f40ee2c137b8b0415a80136b1b4415a2c1056b4ecdeeb3659f30794382ac40a1f6815a2c137b8a7c15a09359f1bf476a09337b8b05e849242e816f89f4d4d,0x1266a7fc7840ad1621bc90126eb1d9287122a49602601f80b07da1609b581220ac4010650bd03c21608a7c2ded3b3fcb49cdac81449202b53c0c302dc0ed922a09159f1fe5410d3b3fc8ac8558d4140496f89d6a3a37906a966c9156a5a8c077cb2b1d9352cdd6a30,0x93816406fe37112487204ab37109e44e6182162349c9d69153ed1b0c5884eb48a9bc9a821aa] (by decide +kernel) hn hp trivial
def s136 : State := ⟨[221,228,247,240,169,204,203,190,165,229,248,261,278],0x880000402300009ba0d8b520fe843e1e89fa7affcfdfffe4ae0f3f21d3c19a10f5c0a060640c0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p136 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s136.OK f) :=
  refuteChunk s136 [s135] [0x13f934ccff22c1056b4ec5820ad05602ada9a4eb3791c90bdc0ad0480af857009005602ada9aa3a27d1c90bdc1940559c59a9a4fa1dd17b8324d3b1db1c74bdc1aa1db06a8154192160acd8e485ee6a42cf96607f204702ad22a3c25958239a9a7242759bc8818404,0x11511f240b0e475fc85bc0b027a0d501c4ff2d277a1391d0026fe37496a853e2c4500280076c0ad2f72cd922a9e20301b0cfb44c74049c90582d3a160a8016565ee0569c903284a1382b4ede84b3e69d0f0899c0ad3f90b04ff2a3a3618ae0564f5304702b499c2c4,0x169dacf96600ab39235349f42c4055065415a0ac16202a80fc07c05681f8320a3a48a9b596600ab36513ac9902b2056b504bd018e2f728e8324190055a004e104e61dd34cc122b3048a8ee83241900c7139947429f0388ed8354b3b05534ec53e2c427586a9a90bf9,0x159f0160fb42c136b0245a9a2c16939b580fcd4d0498b11838390056acf92489123f63534582d2736b01f95e009316230707200ad59f2490ba05be59b1a7072005e6a434e9a5a92459b17b8e48a0815605787847082ee0ab0ff2b300569fe4e10d4159f1c1476cc26,0x6710d4b37f1bac7201840d53520e48a306a41c14354b363921b21a90a1c1df0ed9438915] (by decide +kernel) hn hp ⟨p135 hn hp,trivial⟩
def s137 : State := ⟨[214,247,240,169,204,203,190,165,229,248,261,278],0x880000402300401aa0d8b500be053c1e89ca7affcfcdbfe4a5153b21c3c0da10f5d09020640c0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p137 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s137.OK f) :=
  refuteChunk s137 [s131] [0x159802b5e806cc6a582b40e20aa26692207362a26a593251ee29f049b43c99207e15106a83544ce0550ed40f23b126912e8720afe37f0ee43540aa03bb53566ca0a368a47166c0ad3e3139877ca142620ef8974d43484920da900933e892987722a259b1c74e10508,0x1253352166cb332db3520b6c27e47c35183326ca2d227690386cc40635183324f51dcb4ccbdca3a27d01f80f24d269f0a5967c0aa6a689e412649e687a38cdee4c903b82aa09c49e37b824c2ce3973e4b43c9929246a18149a4eb3e6a59b300b0b1014fb52d67cb3b,0x10c90ed858807e3778ea5058a0d40082b45883b60c901f898e07948930a051080105535351ee80137402b4ddec3f1d80b05850d4d7a8064077c07e0c90ed858872438eacd8da208b1d281ec5584d769da8e8122d48151350d66ab3627a82b4bdc3be2730680ba0d43,0x16a40ea832408e380a400e486ef1df129077c1924049b90b90912401244832492440602b52487240c717b853c07e1622cf853c07e4920b043540aa1dab49d1ee07a16206a815407757f024d1c66c816201e87600aa6a4064124807704801dd22418e6961c2077c4ce,0x10d01c903548f73778b053ec9273deaced1c6b306140a78fd87241d80a387823b51cf8f24db419505517500b21a83842448588f3f48906812123b90d03535a9a3c93f606a8b847241622449a6609351d202431c9244891f687780aa0568b109f42c416201e415a724,0x15950a88dfa3be50a02a877c6fd03cb534e484d7699b46968072414c24551f02c16a6b4d81586fd51d3535a5a29e055024da5a6fd59b02a858290937eb51c7541aa50a0a781264ce15101f921209335106a89ae6fd03f0b04354a14055024da7407a1da9bf5a262ac,0x19c420309f480c48a8ac9474b2a1db2cec9ea4f56878e5d66c0ab] (by decide +kernel) hn hp ⟨p131 hn hp,trivial⟩
def s138 : State := ⟨[224,247,240,169,204,203,190,165,229,248,261,278],0x880000402300001aa0d8b504be0cbd5a8dca7affceddfde7a00d5b25c3d09a10f5c08424640c0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p138 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s138.OK f) :=
  refuteChunk s138 [s134] [0x11da86c8bd05083722cc1a4c4d71e13535a663b9160a024de4d3326b9b0c3402980ba01d45825c059b2c281263b958aa02452007c7a7ac2878292715120256401a03790ee85821a02779fb1a9ad2c5982c81a744c905534cc5822be3619af124e1b020610127100cd,0x126baceda668fc0560b04e483c24048ac89886ca1da8a7da66d4b1e48ed4364d4159f202453e0930d80f24bb81b21d20ed43645e81ca2024d944d22840650154927365249c57cc3e2688f05038d3315120703401923792024e482b21ca06303284c43f61fc49923c9,0x159b278966c3b548a9331a6691c3791c909747ec0d93100da28012f41420dec4d71da8ac8354b300d506501544d10d134d9a8c92748a9345a8e1811609700344d4d3651a9c7828c03e01b147822a259d8ef96143b91608a88de4809392170032407c4049c90ba61b2,0x169d0681a741925980ed9a9a4f53790ed8582b3003e2c98de407c5932c140729153793534d943ae16093e90124f52021c91a9a3a21db2454306d3e6a38b05238d4d3921324bd08013f617a10026d12841bd8b801aa0ca1fc8a1007e03b9bc90123a23920f09a80d33,0x10552cc167c4fa37930d09f41aa1dd1399a9aa13509b4f84fc3c91622471a9a4fa59809f876a18058aa80166c6e81dca4549ac91c6a6969053cb3b59b02416604ab5131bd8b54d4d48a9bd93b028d48aa84d00291c493b0752387ec361b4b827009314c2bb1426292,0x2d4d] (by decide +kernel) hn hp ⟨p134 hn hp,trivial⟩
def s139 : State := ⟨[220,247,240,169,204,203,190,165,229,248,261,278],0x880000402300011aa0d8b540be043c9a99ce7affcecdfde5a3151b21c7c09a10f5c0c060640c0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p139 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s139.OK f) :=
  refuteChunk s139 [s132,s133] [0x114c82b4a104fa5000ab0fd45080c92cf87481880551728e2c3b815c3534b940844740210564b40404b504fa807c1d23070de60840d93505680e3a0423071680a3a51334709ea29f27a8a7c0fc3c927aa4549f291c69a2cd431839469c93e499c08450a0f08810404,0x11d82004deca122840621474d4d14382b547492d0422024ff42963612d00e100ad14f8630a104fa37d0a881540714049324108b4027c9310d78a3a1e106c12486e905681f122a7fa1e09fe879229f03f24b50130577a9b0791c60763749c2053e2997a9864125a29f,0x13650f0566cb363ea13bcd945a41e08b0478516426682ad012903595a85cde44ef0d9353477c0931c813107722c15952cd89880aa0d82050bd08142701c2102850827d1030dd23a40420a88784708496a024ff4299404821125a0845a01b289f2b405091c9076c07e,0x105614201166d105694209f4d41273134878516447d2cac9ea4d20d91c9122a9033650f049a282c1e08af87840ac3698ed50585e858aa40c7841b228420b036081c2f420b0e485ee2701b441160ad4161c20a104fa587824c156b2b26486c89a2b2b404acd89a2296,0x33899c439305344d70d920240f83be] (by decide +kernel) hn hp ⟨p132 hn hp,p133 hn hp,trivial⟩
def s140 : State := ⟨[212,247,240,169,204,203,190,165,229,248,261,278],0x880000402301001aa0d8f500be143c1a89ca7affcefdade6bc051b21cbc09e10f5c0c020640c0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p140 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s140.OK f) :=
  refuteChunk s140 [s130] [0x10c602a8e0ab2b0ca02441547050d80a7d6806fe3662cccb6c29038292e810818c34c8210818a1c48e0ef87747050482cd40fca141e11c14784b3048e0651666a266a30ac81201a20472898e0a3c24ed30f10584ab1d20e71a2eb330ca10314744041511c22710508,0x169a1010364b2b0b89c1477007e595b4ea0b87055958ee00fc6c92e428990383b42d881f832a0912021010360d1a59a8e516562b869a10103640ad1510ee01542b259301c47481b00d41b247744ba0550ab07603ad0d806a052ca081db30f451a07e03a92d4d4ab20,0x115c135c99c08a368822876a4c91da343432a09125d09fcfd86d66a4172162a90150002447704ab23c816012200959b1bada904d726712e8dd66eb13f8e509922b80d9065415aa1358e86c07723b903b06c1a904d748e2cd8dd6d480551b5da684043648ee00fcd34,0x11df2870dfc6d60421c140fc0aa35e024560ab350569bac992d1c1d4abe9a2627e04502b566c1b01d482b496a3a90d70245a90d291d4ac15a421b06949bada906eb0d934e5a6c0ad5099b0c770d4136193241224ce6a4352099cd482439bac0ea08a35e058c3640ad,0x103ab4a4daeb156a09310772924] (by decide +kernel) hn hp ⟨p130 hn hp,trivial⟩
def s141 : State := ⟨[214,117,271,240,169,204,203,190,165,229,248,261,278],0x800200002000880a204823006c1980da9440fe26341d89ccfaffcffdbfa4a53d1b21c360dab2d5d09020640404202a18101000c0100020⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p141 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s141.OK f) :=
  refuteChunk s141 [] [0x15181c743644ef408935c5440843f620449982ac4088a8876c1aa620309da8609359b34f80fc4ef2672cd899207e1df2044e10b3638e9c213ced4b59f2cd8e3a708484824c744a1450e350c126b36045acd9a9009304302b4e10d4304482189ca7ec056a0449ead4d,0x115102080fcd3637e8a7c1160893fc8a7c06c03382f16c8dde7081d206a89ca3883778a7c1267f9392099cdee7c95880634dd84ef1e486a98525133740f24126d0d6141aec53e4ff0568a7c792e2468e343c0661957120e849ea28b59b20449de71d277a024dec1b2,0x12842cd8ba8d4b2dd944c77c4ef408a044a104f526620449de6fe408824c9a407a0d51c90ff24c703e1c04764a3a401064878228869d8ac9a862ac04334f876c4ff0d524498368113778ec0122811284350c7601b0284b471a1e1991ce81f8112d0f] (by decide +kernel) hn hp trivial
def s142 : State := ⟨[95,217,271,240,169,204,203,190,165,229,248,261,278],0x2000800008000002008a02204823000c18a0da9640f626b43f89ccbaffceddaea4a6ad9f21cf70ba12d5c2a22064040420281810000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p142 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s142.OK f) :=
  refuteChunk s142 [] [0x140a06c01260ad03e3094d900ad26b966187a5c812f9c740eeb360d40ed853e1ae38082449981a60c91b3c9a23c241602401269d13d7a49c71e71d49381cd24ec3f3d79b4c7181ae1d1931cd9e71d0499bbc9ca0ad0d420503c840c0c934d9058d27595b0d53ea811,0x103e9bf60a2b367230a641264ef38e86a80fa09303ba3e1028f4f1ce1bd83606f627513941202be3721395a4a4e5266069922a6bc3f6307522a0ad3f623a9a68a1248aa4040fb0510d020b0e3a09368786a89de09303eb49cdec3b069293949981b00d306811f082c,0x1160824c7460790ca0f09a683be37ebd443607ec493a0710282a235db0c4746c33056a49c70e07961f82b470e07c37b0a780e84ef05682ad83ad0f05682ac74607c0499b901221b01da142015a29f05520503603a326381dda1a07414d824c9c00ad0498e7c524d0f,0x9b3c1221992e9b4fd22a6e82e99331206708374174c9d41955180ed8e10c3f26213a856470837b1b3010870827502445587080d32cd8e3a3be056b0d4decc3f2f41334dee3c20462cacdec4ef15f02a83c807404993bd87e3970c80a881264cc] (by decide +kernel) hn hp trivial
def s143 : State := ⟨[97,257,271,240,169,204,203,190,165,229,248,261,278],0x800200002020000808882204223220c1890daf448f62e341f89ecbaffcedfaea6a00d1b21cb60fa12fdc8a02064048622281810000022000010⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p143 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s143.OK f) :=
  refuteChunk s143 [] [0x1266b0d4332508493b53076a2ac518352c9fe9273f60699424d4b37e8ee4156d4d27a824c76aa3a37e8ed4156d4d27a9c908080731dab52012619569b13bc0f4d4b0cc89e49de3b9384024da62b0a366024d1c63b9392171d6408e23590a88dfa0776a693d41a20cf,0x11458a08e4807759b1bc9a9a4f55958ef85584cc3840ab03320914938aa40f6b33154935d47429f45892d496a07b03cb03c30249203e93109ae82c595931032840c2020a894746ec0c5a045e80d1c048b4d166c8e30482c7d63ac274048ee43606bc14fa49d81e3b5,0x12e99c74e3a2c126b0aa453a0931daa3bd414299056bd091c6d365850b04e4807726620445820ad37782b4e485e237bb0a098e6ef05681dd022d4d59b343051606f484abf09345ee59b2c48e3a70114facace3a0770c4860c9f26f603d9ba00eeb253920ee4970091,0x12660ab10224ff0f245903544ef8b213380f2b14277ac5099c0795998a791c61951df2c95a96d3e7a88e2077c1aa40893bc7684e50d5024ce10077408a8491a2b074711f14126b0f049b4d80ee3b9408b4d8dfaf4059b0ea40f23be7a02cd8354077484a04431607b,0xa00476c6fe400824d6662c105693fd22a09027f90308089154e31f69206d4b2e802b45824ff0d40ab07847051562cad022f422f702b41567242f713fc7724eb39217b815640c2021bc966c4f53791c909ae2c11562044decb0f1dc93d4808927] (by decide +kernel) hn hp trivial
def s144 : State := ⟨[87,257,271,240,169,204,203,190,165,229,248,261,278],0x200080000808000200028802284023220c1892dad448f626341f89ecbaffcedfaea6a00d1b71c360ba12d5c8a02064040622281810000000000220⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p144 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s144.OK f) :=
  refuteChunk s144 [] [0x151d1bdc156d4d27a9c908083b50d51bf49de1aa049a0449de0741da0698fd809051820443544ef6a434f9a62b402648ee4126b362db28e9a7cc40048b5356807d504981c985081139234700ee8113689bf8156d2e592ad0164a4a803ba044e484ff6a693d41a20cf,0x11591324dfc39f04892d4768b251dca4905584cd2dd8ed0d943b5481a8e90186ca20206c03320915879a7499a07569392cd24ea3a40606c0122811284249cdfa1a636d1fb0e1008f518352c9fe9273f60699424d4b592a044156d4d27a9bdc76a81137bbd09a486d6,0x159a9bbda1a0770392044e4871d61f0a1564a71d3843470da207740882ada5cb255a02c949500774089c909fed4d27a86a03444141db0ab01223be61f06a034c7160489c2124e2a305501e5c8ea1220a0ed83506e90d801c4828d2c055135d66c6ec0c592e4d984ce,0x12670ee566c6cc2548a7d680f422db35341224a937781dc73e07951d20b163480c048b49d0221aa2778ed89c08112660ab1a964a914f8ed898ec350d5063876c4ef408b5350027c809f2780fd81a64088699a4a6da0390f2434c4e5270352d5ca07014fb4356806ef,0x24e004806b89d6d4b6a59b58808a301561bf8e3a0930488ed8bd01ae15602ac1220aa26b9c9124e80c1d49b309982ac40893fc3c807a14f06a89deb3e6a5b4f9a90276049a3e1a9a6ef272824435470803bad01634d3e] (by decide +kernel) hn hp trivial
def s145 : State := ⟨[157,271,240,169,204,203,190,165,229,248,261,278],0x808a02206023000c1888da9460f626341d89cebaffceddeea4a20d3b21cb40ba12d5d0a0e0640424242c1830081000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p145 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s145.OK f) :=
  refuteChunk s145 [] [0x148e0ef83646fd0f2353410c91c1d21bc93d41a80550641a864141d20e1122ab400d00ef8de4d4140492e075c1a8055350ce2c7086a18ac85641a859f06a1a86b363841421a867d43678b047622ac392350c8084046a1b50d2388093df1011a869153921bf41a20cf,0x1055acac98e4ea154a00477c1a615606c8e102c11dd02b0dfad430d006c1012c3f41602a8a104c4404974d22a72459b23a09a2d4b4f609f90588ef25c350c8084ef6a1acd85829151df1c90decb351e482ad2383be6a1aba07624c74008ef9a8672438eac247620ab,0x127f901122a80c1d4931c55870837ea0049fe1e459592f49d407714d0ef8dfa5b80c18a68e026fd0569bf48186f21e482ac3543ba61a931c1566fd2841c9187eb3659986a815450838e9c90dec1e40d502a85644ea1db2ccc5820ad03f13bc8083c90c80ef87643ba,0x12f7064815a0aa59b2455012d0f37902b4bdc50927f8b0476c5ee05682acde440c20202b435480948a938015ac344048ac8536e461609c7432419004330d05245e80c80210bd038c698b43d66c6f20d720245820ad6989f51a966f26a1b50c3602c11db02a9a866f2,0x15180ee81569ea40496998786f216082b4a124ff6a597a015a0ab1dc8ab05340861560a6815a0ab36b06100e40ad0d5068123891c4048e3c536d4b7a1307076c19005582254742b2] (by decide +kernel) hn hp trivial
def s146 : State := ⟨[117,271,240,169,204,203,190,165,229,248,261,278],0x800200002000880a204823002c1880da9440fe26341d89ccbaffcefdaea4a42d1b21c3409ab2d5c08020640404202a18101000c0000020⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p146 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s146.OK f) :=
  refuteChunk s146 [s141] [0x10498a20da28113921bf4784086277a0249de81137eb535a90811277a04584e09340894209a46fd408a3a8da61aa1df144ca106fd408b534decd4859b06a8e105085a028e95fc4c90ca824d66c0914089c91680a3a68e065566c09151d0210dfa8116a693d41a20cf,0x138b1c2053e3a41548a5815419914f81f9a6c1b01d90a4c3500aa0d806a0d8408426b866453e8cc0d11ae186282c04302114747082690a880fcb400488a8833229d156134832a3b00d80a898221990489b45022508142b43c0fc28503f34d947408659593bd0224a3,0x10c69c0434c90c4062cd90228113921bf43c84e526b8ac92182ac0cca430d1c6872e9933055870837eacd8e1028e0410ab05821b21e102249de8116a6ce21012809043021010c0841da02190224140d3023c5883be59b069985081140486403443b4408a024320414,0x25084089348e3a4ef404acac9de81114d1c04a104e549682b40fa091613a044e486fd38b0231a586c2042122c10c0844939c748183901d22044a101b0145acd902272437b2cad0127d4] (by decide +kernel) hn hp ⟨p141 hn hp,trivial⟩
def s147 : State := ⟨[271,240,169,204,203,190,165,229,248,261,278],0x8802204023000c1880da9440f626341d89ccbaffceddaea4a00d1b21c3409a12d5c0802064040420281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p147 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s147.OK f) :=
  refuteChunk s147 [s146,s145,s142,s144,s143] [0x140893343600ab382b4800fc6fd28410514748e30d80a7d83a90c37f2d005441b21dab075a864a369fb0fd47408f14d01c43644cd69a07911a26f61df01e4dec1aa266b04583ab0f151238da1eb0f048b0751c60791c381e50181b04089c9166d38a6a6ce26710a3b,0x11561c2076881104814210382be056973452e6f2048249c1544ea26bbd45ea24cc0481c050046d14061fe45641ae0c98a2c34cc1d1e11c90dfaa306a5b43c9521a637b16f9a1eb353840245a828117a881f450a6fd0d40a1435009138402b49984cc0d806a0dfad27,0x120a063124e1b0055024502229f04886a0e2cd430d42cd89a270815112e880892736882449664b30d406993ea3b42e11b9050c07d5878e7c96692751d20303606d1048a044a10c3e0d501f89de40440a02ac3c80935878a880f21aa368a044e4829904306801204d1,0x16a693e4e10b0f1db02ac1220ad27fb5349ea9270d802a9c962990d80ac98624c459b0ac94746de264863010881149386c0544d2c0c602100f42ac689023d474927048204499a6d1284249c9fe927055b5349ea4045878ed8156d4d27f93d41a20cf9c64e2d41291c,0x103902b415409159b0ac90124e0056824410c903382a80015a2c127fb4e89ae3c269d02ad02240c38e8b0415a1ae5958ac8de43ba055135d66c3c93920b0481892749393fc3c872459b0f2415a2c148e024cde46e40498640e0229f04982b566c7050569c0415a086,0x12700ef9c8e90338282b4156b363829380354c1c] (by decide +kernel) hn hp ⟨p146 hn hp,p145 hn hp,p142 hn hp,p144 hn hp,p143 hn hp,trivial⟩
def s148 : State := ⟨[227,240,169,204,203,190,165,229,248,261,278],0x880000402300001a80d89400b624343989ec3affd6cdece4f2053b21c3429a10d5c080a0e4040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p148 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s148.OK f) :=
  refuteChunk s148 [s129,s128] [0x12841011a267c00499f2567c7f96202cac808b2b277acac15a7f969382ace3a7080d94e25a9a2b225a8ac81140aa69dbd45a681a86010ee03200aa15928e91c27ce48e0ee877490a583b4b011c2a248e0ef91cc2b20430ac9a5808e40a0a8831870828410127101e4,0x11d49fe415a4e03840ac8e105ee0569fe5a723b015902b48de909049b0d0f92b3e60f0e40992d2d0569c74b5a39714981f89928c81d4861166c0ad0569c756567083842344126d3a0568160ff2d2736b17a09de7f914dbd4d83c92404981c566c4083841020e100ad,0x12671c588083be3841c209ca0ad406413812629b7a9a4900b016f04981c5e84b3679d0611a52276036b49d66cb2b056b49cff25e83842345a3848f0293d0966ce2c0c22cd96560ad59f349cff25e82778b0567c6cc04313941160ad38eb5185820ad3fcb51857cd43,0x1400901015a0aa27783349f270816097b815a0ad3840ac98820aa1608ac815a70805530fc9f27f93fc89cc71807137b0f249c071d69a0e30dec4e03fc9011a8c18469c9020e3a708277b4c84ec3c90392448dfa4ef38eb5192003c937e93a9a4ed0f1d09fe5a1a71d,0x1400a47015ad4d2f420700f82c16a69c74dec4ef1dd35180f8d1f1609bd9a9ac3f37b200415a0aa2f41b90e3a6da4008b107742c426b86b900250827790109ae3ba160b5358827ec] (by decide +kernel) hn hp ⟨p129 hn hp,p128 hn hp,trivial⟩
def s149 : State := ⟨[223,240,169,204,203,190,165,229,248,261,278],0x880000402300003880d89408b60636188bc83effc44face4f4079b21c3609a10d5c0882864040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p149 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s149.OK f) :=
  refuteChunk s149 [s124,s123,s120,s125] [0x169dac502b4c2659b06c94746a70d91b1499c80c0c99b781228f736b06a1a3e4ac61e0a6566cd3a0c99b781228f715c352099c7050d82851a72a3a406352015a0aa3f606a140007c2df28005706f75901bdc30817c0d91349a723c959b02449d41e4066ce26710404,0x114f82445700ad5980b04154d4d27a94243c938a1da824d2382b850401f0e0a7ea160b53415ab2b3688ae187ce4c1daacac79226a14806549a2e4e6a382b4154d4d27a93a85880ad2848ed03500912670ed03504b00488ed566ca3a6a406c03507053828ae0de4195,0x169dacd966009116082ada9a4eb4689bbc9585c814f1b591ee7ea382acd8dd607e0268a7c52618459b1c1567cd485049338d90d481df0ed8a26a3a284b53415a8e35999b289a207d4f417084fc8fc374351876a2c116202b54266bc2daacc0dd0d466a38ae05820ad,0x6716b3e02c1fa8dac4c7160acd91ee5ee05697a01222be15c1fa80b04c716082b4bd00ad] (by decide +kernel) hn hp ⟨p124 hn hp,p123 hn hp,p120 hn hp,p125 hn hp,trivial⟩
def s150 : State := ⟨[207,240,169,204,203,190,165,229,248,261,278],0x880000402320001880d89400b604361889ca3affc54dac26a0171b61c3429a11ddc8802064040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p150 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s150.OK f) :=
  refuteChunk s150 [s117,s114,s115,s116] [0x12f41c7478492d37213e4e2c2c12669b58a1071d507349c1585e813f09c432a1771d08e407184ce3741c747203a90c213bd64c3a94740ea49f20aa0d93519a72d360d91c2032ad4627c9770e105dc03f01f5a722c16a6b5185880ac1e11010e10508202034a710415,0x136b27a02e829b59f02b49ac2c42668f093d0166056824c536b3e055a8c09903c259593583647080569420582b3e5070f093d016614d82b4dacb3e0558b04e100912640f096561b226b2cf83106bb03cc1380e8d3359b0ef81542c16a686c8e3a70838e82b5a9a0ac,0x16a193345826d66a682b0784d431df12e877c4cd1e1024c122d4d0558b10e10d0d14606541583a116082b1a268fc0ccb4e476c19514301f98800ac1d88ea5a8cd3669b13345826d60560f08e3a6cf1560ef89743be38b0241a580ab1621c208081e459f17707842c1,0x19c5ce2a712d272db12e836429b69b066432ae4c05581800fc9e2151024c9741b2] (by decide +kernel) hn hp ⟨p117 hn hp,p114 hn hp,p115 hn hp,p116 hn hp,trivial⟩
def s151 : State := ⟨[222,124,207,242,169,204,203,190,165,229,248,261,278],0x10000000040880010412320005881cc1410f617bc18d1ce3bffc59dfd66b1179b30d3629a15ddc8903061050ca0201410320004080041⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p151 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s151.OK f) :=
  refuteChunk s151 [] [0x1056146c76a51b59f1420fa87042671c59a8cb3e3ec9358a3651b28413e41584150551b880fc4b81daacf882a51b2779338e084cd1dc81f8e0a1b028d86a81224b90cc824c0fc7050d8146c82a2a01d48244dc407d1da8ae167c70827c9bf544c1b215602b1a9a3c2,0x127cacf8b90a3a28d8ee5a6829237f01f882ad3338413e5c94d3f1d493e415417b0550ec0b90292382acf8b6a3b51d6b498e3a51b03f352ce0a3b9699b4cc52428637f01f882ad4669cb4b082a70438201f8956a262620654b9ad462f7351967cb3e04994209a451b,0x138e8e41c9428838e93bc99c07e6999c209f20ab20ab928dd219535e28e8b544151da9c209f24cc05534ce0bcd261da8654e3a0821d69c75a627051da82ac92c07e28db4d075a1b2055349d4744f91dc81f8dfc51b20ab518ba63b51d6b498e3a51b03f352ce0a708,0x9c201542ac46e8eb49d40aa59f0ab1a8cd390ca34b032807e51d28989a46fe1608ae07724f9055acf8dfc3b91608ae09f20aa0cc9f6458271d38435345880ab59f0b04e10d4d2691c201582c440513e5a68f50] (by decide +kernel) hn hp trivial
def s152 : State := ⟨[208,124,207,242,169,204,203,190,165,229,248,261,278],0x10000000040880010412330005880cc1400f717341891cebbffd78dfe67e01f9b71d36a9a15ddcc802061050ca0201410330000080041⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p152 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s152.OK f) :=
  refuteChunk s152 [] [0x120a8345a9a0d127c9c205582c40ca3501a664bf37e82b099c0ab2669788e100ab6988655612292041146c82a3b927c9ba457028669fb4c432ad4b68913e4e10d4d20a9b2850c50869a28e8a363c269a1c21a8c2b869a13e4e10d343840bf8e100ac28410541a2d27,0x128d9055a8c4ef1e10ee47840d12779c20582b090ca8f085823c248aa36432a5d31608f09a9a7d969a905482a0d137b0ee45822c10d81bd96560d126493485823c21e10344e083c22690a147844d2049824482a4f91608a3058207e687146ce103b92668b045fc508,0xacd4a3671d6a3353433251b1dc9420a360d11e11c216121990caad007724a524d946c7724a524d946c82a6e1048b5345404d2698824da6207e3740ab0a364151dc86640fa3c238406c80fc6fd0563500dec3c2] (by decide +kernel) hn hp trivial
def s153 : State := ⟨[49,152,207,242,169,204,203,190,165,229,248,261,278],0x8000000020000008008000002100088000460a321001880cc1400f2033418d1ca3bffd58dac67a0171f38d34a9b1dddd8842873050428205110081004000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p153 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s153.OK f) :=
  refuteChunk s153 [] [0x117f146de8c07e0550ee45fc3b50ca93e40f60d117f1b843c80d10410eb4e3a2fe28db4f8e0a4cc13f06180e0d3e2e40a7966607747d06c076a18c2750790b6d04e59506301563b928dacd9a82d2728d82acd781b059a93bda663b951d0bf882a4f938403443c8d46,0x1599a89853c29f1da93e5a663bc0c602ad6803ad1d682083601886a61c203c807b2598e64332082590303d24e1b217f079036492703d8ee5a686fe27c81dc15427e2478209a1a6bc0d80ee5a7c70415102a9ea01b251d06301a22fe27c81ed6800d268c82a987c71d,0x10c113381564150c106c032a708055129815448727c90544e21b0137060876a1b205501f9a6705e61f2c2899cc2882f35303647ce0d9060a0bc2fe5850ee49a229f1d49358364b331ca86c9a4cb265850ee49a271d17f05d01540601d4b4996664f920aac283603b5,0x138e9c04310a2614f86c075a3960558bf8de61e40d82c541560d003213bc97041514fb0fd866b0a0d907915fe18025c10543c88e31dc9c749f2415068b49c7108fa13da30082a0ab17f2431e84a26471c1785fcd338b2974da7c3b927782ae0bc2a21dc8e400fca3a,0x161fb0f87720aa148971e09c0aa61f1c043c81e404313e4ba705e05530f89a229b0d91b089a229b05541785fc7010f231054146de35d89f85360745900ee415429b03a2c2872cd3359f02a8e02c3e27c905566c4b838e90550087010f20a889f21e420ab0080c63a5,0x140206315fcafe27c8ee5a7c2fe0f2350474a1b057f13443c80aa20a8ee4e086fe1d802a89f207714d81d01543b9] (by decide +kernel) hn hp trivial
def s154 : State := ⟨[124,207,242,169,204,203,190,165,229,248,261,278],0x10000000040880010412320005880cc1400f617341891ca3bffc58dec66a0179b30d3629a15ddc8802061050ca0201410320000080041⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p154 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s154.OK f) :=
  refuteChunk s154 [s152,s151] [0x105534cd6143b92689c75a8cd396871335a6871d6a6b5185880ab1e10bf9a4e2fe38e8f08e104b858ab519a723c2055b5341585e86a682b0bd03c227c905482a0862622cad44c3c21e102b0154b3e15c0ee457051b17f238d00829e49386c1a583b904894227101e4,0x16962cac5885ee51d1338570b3e38e8b1015850859f1c7478408e1e102ac32ad3505512cc99c07d1dcb53496607d2d20ec4bdc59e1d886c8570d4d1e10a60582b4059f14205fc2c12668f0877229b5958f08156d461609c205880ab26b35341542c438e8e7432a3b9,0x11e102b07843c205602a8570a3a1e102ac784093048acf85820aa15182b01542b80560f087843c205602a85704b815613307842c16a335352064d21e11771a4eb300561420784d24055acc167c07d69aa7d83640ab8272d0167c0ab1dcbd40992d3f57f06c9c94b3e,0x21aa2648ee567c3c20ca13581224ba3820f08e2cd3438406981227163840b107845ee59582b0e2c1943842898dfa51b1c81be89de50828d8b116562ac1d48ab0122b3e38e8f081a138905528e85fcd461e101240fa4b817f0af8570d46] (by decide +kernel) hn hp ⟨p152 hn hp,p151 hn hp,trivial⟩
def s155 : State := ⟨[152,207,242,169,204,203,190,165,229,248,261,278],0x1000880004402321001880cc1400f2033418d1ca3bffd58dac67a0171f38d3429b1dddd8842073050428205110080004000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p155 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s155.OK f) :=
  refuteChunk s155 [s153] [0x10d8062052c5d369f0a889926e806887900f6b407ac946d1e60ab0430340b683b92e381ec0aa3771dabd187722fe27c81f83c819928d8bf8104d3e382974da7caf303d0ee40ecb3e37f146c3c818c6a08ee40ee705255accc0f62fe20a93e4e100d10f23519a72d2c,0x138403443c87084718a785fc0d120a8ed41563a90d803443182fe0558620e104d16999bf83044f937106315e60d127c8ee40eef592e986c01543b9055174c9f2f5920aa38ce3a4150d806203c8a26055079082a2fe69f01ed67c9e104106c967c9270f201ec772077,0x105507905fcd3e59f0a88992b4037b0bf81a21e403d93bc1a4d1927cb0f8e3a2fe28dac505fc2861b98ed5c78182055146c5fc4f903f01eca366f60f203445fcd3e382b4f829a3b903d2cd80ecb3e37f146c3c818c26b0ee5a4eb3e03b9c14956b3e03d8bf882a4f9,0x49f27080688792710d2837f01dc1043b96a0acd41a2a26] (by decide +kernel) hn hp ⟨p153 hn hp,trivial⟩
def s156 : State := ⟨[144,207,242,169,204,203,190,165,229,248,261,278],0x100000880400402320101880cc1400f2033459d0ca3bffc58dac66b6171b70d3429a15ddd8802065053620201810410008000400⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p156 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s156.OK f) :=
  refuteChunk s156 [] [0x12690b05424915493b0fc82a2a20c234f8dde2c16962cc01a26ef28d9bbc5823b915106c03083b917f0344ba64cd1dc8ed5a964cd25c81f80f441503b9fb0570d1803bb52c5702ac6890ed567cd4d03f1c203640ac50934a01222ac3821c20dac7080561b905884f9,0x13678ee566c8fc1da946d67c18436b0ee587c3b937f0a09a8c1aa1511c21a8c37f1d8866499c2a236f0ec45444ce1511c2015607b0550ee43c809303f01e89a43b9160824c77207a28d86b830409335f0a8812607738286c0a36d4d0f2105435c3b915117a099c2a0,0x169997a0e2c07a16082acd9e6e96890b05a4e3b52668b0415651b6961b3da5a2c103d1b3c7726cf0553d09a243b12640b05a7c71d03f2cf8de41e40489c209902fe3791c20156d46162146c9acd4c0f21c200f6b3e17f1c7476a1b250e0a88772a080f22c800f24ce] (by decide +kernel) hn hp trivial
def s157 : State := ⟨[191,222,95,227,242,169,204,203,190,165,229,248,261,278],0x200000000800000200a8000068a320005a80ce9610f2a3bc39d2ec3bffd68fbee4f325bf28d74aba9cd5c290b1e1050420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p157 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s157.OK f) :=
  refuteChunk s157 [] [0x158834e5a1e4ab1dcb5185708043841c741546c26a334e41542b8047b519a8c08a6a592cce104ce6a33519a9608a38413381560aa05582a9ea208a14fb51812671d0d8351897428d6a3024c1140ab28db4e499c51b3841c20e3a51b2580224558804055833523890a,0x10d53518126d466a335185702ac0478ee54284ba14f8a7c354298039351811cb142e40ec4114d4625d06a9a8c09338e946da8c3c20431c74a360ab0d803347781b038401f8752d391560ae015470826702b5a526c915612e9ea2d3b03f1338e1051b0558335a8c06b,0x1047b52c114d461df2850e100ab0550ef01560aa04512b072cd3a049934a0bc3be0451c74360d4625d0a35a8c09304502aca36d0d149ac4099c1b060f1f8870c4ce0be1c74a367083841c74a361ae15006b85584ba04520101560cd5090ae0fd870814912fc114708,0x103e81d015617737481f5c7207761892e81568f70bb93383640aa0d902a80fc71d14c8e5c1561b25881298dd2d2014312c07727080d83518fd85d00300ab1a8cc3d047c14564d04b6a582289704a73ed1c741543c25952851a8c0aa619b4e5a404ce3843519a8cd46,0x47782b20d902b43507ec28d8ac9a8c09115934e43503a537482441560aa693a850dd271d36182acd8607d03c9af1a8cb3e] (by decide +kernel) hn hp trivial
def s158 : State := ⟨[246,95,227,242,169,204,203,190,165,229,248,261,278],0x200000000800000220a8000048a300001a88ced440f323343bd2ccbbffd6cdfde4f2053f20d742ba14d5c080a0e1151420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p158 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s158.OK f) :=
  refuteChunk s158 [] [0x16a334e4bac08f2e512e097091c4020ae0564397612acf966c6e905527b03647da595351941c293056b4805366d6595242878471d6189c7415a6af1d90e5853671d1dcb519a724ce3841c211c60630ca8a1015ad202560f08e3a80138e9bf43022c126497a09f21e4,0x12cb02b40e4d462f4063187e4c969c931c1540ad59ab4b5238d432599f38dec7ec6029338e08c3f47d34e4564c3f0421c20154d471d90ee80e82c12e0352d66c6fd2e01bf44fc90a055a00451c0aa0c2350410ce326a32d01a722b81e1352cd7647d23c23a8108b36,0x11609b900f86d61df13bce3a51b37b135c9ae3ba16082a89de0cd59b0ee49a271d6a334e5a9629b03886110020ad0558af9a5880116082b41567080d5023d2380aa160b4c49c0b36400a470e3a70815c2470e102be0d83d0165691c055a004dc82980c6301498e5e8,0x16a58ee80f8d1f] (by decide +kernel) hn hp trivial
def s159 : State := ⟨[222,95,227,242,169,204,203,190,165,229,248,261,278],0x200000000800000200a8000048a320005a80ce9410f223bc39d2cc3bffd68fbce4f205bf20d742ba14d5c090b0e1050420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p159 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s159.OK f) :=
  refuteChunk s159 [s157] [0x125f823c15a1a83843cd46d49e22562769e842998273d55a345c86900a48a367da0d512fcdae08a047b4822c408a2db146c94c4bf5951788d5027a13405dc78409304782b4d942b215602285701ae15c02285584bf0560334e102c15a0202815ab4037e946d0024f9,0x105502b4154d460569bd92143a404334700fcc3f38202ac19ad480669bf4dfa5c06a3135c4fcd4b13f135c19a91c48502ad00338828d8f0876c1810ca8ed80e619505681f80fa4bf1d4c17853207625d0ee03541775950ea4bc40cd15c1b5876cd131462c400ec7f2,0x14009bf4e102be48e02ace103bc1591ba057017737e8ae164c2ac270247100251b3e717b8fd87083f602a8b9070438b1339a8e91c50a1bd8dec0ad] (by decide +kernel) hn hp ⟨p157 hn hp,trivial⟩
def s160 : State := ⟨[246,108,227,242,169,204,203,190,165,229,248,261,278],0x100000000400000990100402344001a88cc5454f323353bd2ccbbffd6cdfde4f2053fa0d752ba14d5c080a0e1951420201018800004003000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p160 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s160.OK f) :=
  refuteChunk s160 [] [0x16a334e4120d4b0c9349051a0906a5acd877c4b859501d4d903a11d89f284e60524600160526d4b6900a6d2120ad68e024cdac18459b2c81a8cd3960f27411c40aa59b0610360b200569c74784708384417812605836b24001261b20568f0966cd273fc97a09de1e4,0x16939c7566c0ad59b1ba09c00ab3fcb0fda8c5e86a317a0318f40264b4e4b7c0aa056acd5a5ad432599fb0fa40ad2671c1187e8fa69c8ac987e08438402a9a8e3b203f0ee85825b413f01f164cd4b37eacd81567f90c234e45640ad6a5815c32904e14509ed640804,0x13f892e187e2be2f41b5877c4ef38e946cdec4d71dd34811acb2624f01f1a3e6f61609bd8a360aa2778335a4a07c36f023c540072251823c0f8d320d91bf4e104e014f8af83607083f60af89c0b36] (by decide +kernel) hn hp trivial
def s161 : State := ⟨[95,227,242,169,204,203,190,165,229,248,261,278],0x200000000800000200a8000048a300001a80ce9400f223343992cc3bffd68dbce4f2053f20d742ba14d5c080a0e1050420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p161 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s161.OK f) :=
  refuteChunk s161 [s159,s158] [0x13641c21a8c0890431c207621993808ef07521951561bf500251b69c9b5987e0d136b06a815680127306c83607083748e943641b027302b035c0aa27302b01260aa0cc8654a3651b27302b0154d4636b02a80e81b028db5189ccd270cc86541a25080f24e267102fb,0x136b01f100828a1df0ec877209304793981580aa25d12e81540740d92ccde740aa48e06c0dac6a561f9c74dac4c828dacccd784b346e82b011408f0552cd43643a959f0229a8c5ee0bd04fc97e36b0378dfcd662931d4946c9cc0ac0553518126f510cc8654a10d34,0x10c22cd9656d462671c209a40ab0d50a3430c093273351968008e38eb51811cd462690ec4558d465a002b4360b2b28d9c74a36b2b0559c74e104d2055946c1a21b006694211f0c3f59b20041586f62840335a8cf3a0498665a8c0912638aa50026d628db4e4552d1f,0x105582a898e0aa0568348dec51b14f8ee85303a461f9b507203840f230d185105037eb50d66c0ac50e0b0477c0ab0f2146d002d4615c351872039015c023a0bc2b21e13518564a1c7a12cd8dd20aa0bb81d4360b2058802b565471d6a31338e10d462f72870b801aa,0x137b146c7742c17150b05a8c4c904305ec098d3a6a1a85074638413f1bd92141e451d02b4760708] (by decide +kernel) hn hp ⟨p159 hn hp,p158 hn hp,trivial⟩
def s162 : State := ⟨[220,222,247,242,169,204,203,190,165,229,248,261,278],0x880000402300015aa0cc3550fe03bd9bd0d67bffcfadbde5fb159b20d7c09a14f5c0d070610d0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p162 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s162.OK f) :=
  refuteChunk s162 [] [0x12599c2099c91c61892ad87a4a6035acf8956093149928474817c2db01f899c3b12599691eaa4ce1d438f452c08459f24709ae3b650a024d40029f69386202f83c2693a8980e46f659f062078491c3822cf923818851312fce08d4c1da92fce08d412f720249f2d4d,0x11e482ac58291538417b94145d005528292126d725301f415a4ce5131c20bdc6cd0452899438f5335a81f9a6ad274600e887840ad3f911603540aa03b2caa0a83b66901fc8fe4c3369a85f094ec315950a4c754d350ca81f542870815c02b4fd82b80cab518114d4b,0x11d88b101264ce1dc2024360b300ca3d08b546f613ea02567680a59806a85883c227c81f40f8d2603d0ee432a2c448aa898750a1c26200e45703b06a09c10e103c23840ed831408240512e4dc80826a097709f28091df0af85643ae055a02472e07935e2470792d1a,0x16938b056604d77aa81f89f304e27c81f964ab335001b0d5f43c25132cc077091c27c81d1a825ee48e1b909f22a248502116603a86870b05a269ec04220240e4b3014b41785886fa48e0b1030480a59820280ac5dc16201c49f22a21e13d4cdf40aa277860451091c,0x12ee0b040fc29f0c406001264ba25d024c5825dc1e11bf431491538435056804f927c8a7c3144d246f82105645d62e51338b54d271310a7cdd20723749b215f4a1414f89a00ec3aa48e13e499c4f916082a96546c126724709f2d1a4049fc96662c405534b05880ad,0x23be15901ec9ae3b64048b04e10b300d902a96665ee484aca8d86c311dc97b832a91c4718f0811407e48e2ccc76207148e2ccd2384d7038a4709ae280404accd012d27] (by decide +kernel) hn hp trivial
def s163 : State := ⟨[195,222,247,242,169,204,203,190,165,229,248,261,278],0x880000422300005aa0cc3538fe03bd1ad0d67bffdeadbde5b00fdb21d3c09ad4f7c09130610d0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p163 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s163.OK f) :=
  refuteChunk s163 [] [0x16930e8815409115c0ae1a660910caacece0a6b53828e88108aff26724701540cd0c928e89ae2c46968b1124e2a204234987820aa0d906c0e0ad2648e02a91e64d769d8680d944d760d03349de7046a694209ca0ad26b8b114742c425082100fc0aa26b8ac9a82809,0x10450a8899c08a59d9ba4974093374a870dfc68f3f6021099c91c066932072c2ac03f1348fe4a2603d2899650d2616202109a4d26277a47075c7046a3935c1267f2055024524e0aa16086c11f04ce0d906c8e0a91c1511b30956b3047c0ee4e0ad3b57fac95a760ac,0x10d81c15a6619506692fc9f20cd4ff9c15a4c4bf27c935d66a2b826706c83501926a0a898bdcd2603012cc34090a59a9af0570b3515c12fc3600cd36b06801223ae03b8a1835c1a015c13a85647f215c23e099c91c0c30ef91f0d0c267024c1144ba0c99b28dfcb3b,0x159f24703640cd14b0f085441940423518bdc4ce1cb05e8e0ad4b69dc15cd9505e2558180d44d1c5a01b294129da5999b0cb804d70d034b12383a2361817d4129da5941c149662b8269024c99c08a2598ae01266e92670229a4c91c06682b5a826f66a32cd5a723bc,0x114b01f8d867f21de06a819a0ab] (by decide +kernel) hn hp trivial
def s164 : State := ⟨[200,222,247,242,169,204,203,190,165,229,248,261,278],0x880000403300005aa4cc3511fe13bd1ad4d67bffcfadade4b8059f28d3c39a1cf5c49030610d0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p164 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s164.OK f) :=
  refuteChunk s164 [] [0x148e13487845d01d897405702ac0d903343504a95a02cf9474a1c04981f40e428659f06a83543c23618245c7407d06682083003c21da8ae02f82ac47c13394383b515c0ed05585c215c0ed4b842b20d90ab12384cd51d1c107820cd0a706083642ac048a0110124f9,0x104986541543b614c024d4263aa0499b587546c30d93d0832a0ad0d902ac15407705582a876c2a21cd2851620093361934853e39a1df285123871d38417405704ce50e0f08e100cd159066410407d48e2cf835cb3e0d917409423a40be3534310d0e0c10f08114b3e,0x11dc8b05a724c4066824c12280937e8ac8d982c10480a6076c6da0d50a892383c903f01f0ba080436a352c3205d051328712386e90ca81d8154e2b03b2c1432a0ad03f1ba472c3c238e86a815691c2671c201563bc1db0240ba0b40693172811f05e6a582292383aa,0x52382a01500ee47721aa0d4062c1543b90c8a4700ee6fd1592d0076c2986a0352015609148e1b341084a11e4a849a66f460669f1835490916082a9a74091404933076a3be0ca8ed815a4cc1dab47da902c114f0a601548f81560ee4e08d26] (by decide +kernel) hn hp trivial
def s165 : State := ⟨[221,228,247,242,169,204,203,190,165,229,248,261,278],0x880000402300009ba0cc3520fe833e1e91f27bffcedfffe5ae0f3f20d3c19a14f5c0a060610d0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p165 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s165.OK f) :=
  refuteChunk s165 [] [0x11db17b87741924ed1c9166ca3a0d513254383c20d51bdce3ad3a26b0b04dee07e7a7b4d1426801056b4e8bdc72437b0ae1a748fa03e9c149463a31e11bd9a682c43f48ab0f9070538e9f2565609169d09cc4e6d3a3618ac9a7427359582445587f96a693acde451b,0x13f48ab0588a3a05506a00fc72436b0af81202b80d01c101582be2758ae01203ba40482b057c3ba38213ad4743b672528e8dfc2c41ca13989ae0aa1de064891429f0af0161a74d2e0488ee8dd24e63829c103547040460ac89cc18e1e48b1076cd3a2f4200499cd3a,0x4e103be0ca28e92064eb40086514748fa1e10ee81566f227582b0de44d737f0e4166cb3e0d51338dac0ac1e117b85880aa04882b41582c405501f80f8d41] (by decide +kernel) hn hp trivial
def s166 : State := ⟨[228,247,242,169,204,203,190,165,229,248,261,278],0x880000402300001ba0cc3500fe833c1e91f27bffcecdefe4a8051f20d3c19a14f5c08060610d0c20201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p166 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s166.OK f) :=
  refuteChunk s166 [s165] [0x12df0ae03648010d32cd8e0a1a81e4b0d101209151d13485703b52670f08fd83a41e106c85708092670244a36a3a25f8ae03327ec0d402441203c21dd1c20bb81a815c02b5a906e42e406a0e10c4060eb8a8dc8b202ee2cd832809138423e83641ae51d146c9f20cd,0x151d1f85a4e0ad03f1c75012d2d51301f876a28802f0b100fcb3b6a034cc0fc6a41c3a0243246f215134994740ac15906c94741b26930b047846fd59b02a835051b0ca0f08774a263841b885703b040520243045dc37492ac76a7053710e9035009151d0f085705c2,0x1277824c11851b264863479207104813bcde42b20d70b0544cd2d4048650a361945130f0922ad0d4049310bd0a1c3f0b5045884e01b88b109a4a2669a245458807e03bc58922a6f2056b5050125ee1df0ee944c4c40c90f092025ee0d90a88a36d4046a86a81540ad,0x14051bf4dac80148a9c749d6c26049b4e587e6cf51d0f24e100ab37786a1a966ef264a02567c29e47c01f80eed420498f249de1ae0568af857c1ae0568ae03401944778ee85440ac51d0651a181b20568af83642be1e128e8dfa3b528d8680a363ba28d82a83281aa,0x17239c74720b3e14f8a7c126a13038b070de4809056bd4c7368016081339a6ab2a38e9339ea690969a81f899c0ad36b34b5014c342670b1099c0ad59b17b947491c59b02b40ead40693933855880a26882acdfad274049c207748091609bc877470428428e877c724,0xce210082b81d81c211d00841592cf875018815c02a87845ee51d0f090142b80c83918d7818a0c117716404a626482b415a07e26481e8308e460569c740a4d40] (by decide +kernel) hn hp ⟨p165 hn hp,trivial⟩
def s167 : State := ⟨[222,214,251,242,169,204,203,190,165,229,248,261,278],0x880000402300427880cd161cf307bed8d9c4fbffdf8dbfe4b7059b20d368da14d7d09030610584a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p167 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s167.OK f) :=
  refuteChunk s167 [] [0x12500a883545b6048a0249f2b330d502ac77207751d8ae077270559986c832a3b914b0ef87723a250017b9882b3315c351811cd0c1dca89815ac3e0c902449aea260d90a89a8c08604241783047052f735189ae92761aaced23890a58ebd650080ad05593e502251b,0x104986a8dfc9fa6900ee40e81950d9348032a0aa69d06554763aa1da82a87540932538ed96247b669d06c876a3b61cd285015af421df1b0c1543be03c8ef93f40931dc86c8b80d1324e824c9a40aa69601dce10b3336d8e585703aa1dc8ae166691c04781dd438804,0x11df0a4c0fc3aa0be2470544074049a4712143b950a1c2077209348e24282f85c22f70ee432aa3b0480a48b548092e406803148110d501d0b90a00056824c988d27408a028bb84f95931c114380ab51d06414282c10558ef0fd87ce03a0ae05580905130ea83546fe,0x151306ca0bc5b64009b90b6c1aa2d528c497e0931d82004dac5c80d002b43643be3721c1077c1a00480219a8e18a48601f10141881d80ea12183c96a3310544c90c0431be944c5c248e17b94283c91492851014a1438216d815a2c448a9f18fd891c50017b944c5b4,0x1156344d64c91c38293e50228fa162172077cd360c10b11474d1314f9ba4b5480a4050641c94d2c51d16d877c1880569ba45700841d80621a6c5c80d9062015a6e915c28e944ca1414f024c3041902690f245241880c10b1077c093039a024b5480a4050641c94b2a,0xb105476d462f11c15a8ca26380823dc96c4151d8ed524ea3a15906394741a8048a8ec76c70569d0ab1476d461db344835491c03ba4703608ef2d8a47036404c8b101f80f87080551720b62177] (by decide +kernel) hn hp trivial
def s168 : State := ⟨[246,220,251,242,169,204,203,190,165,229,248,261,278],0x880000402300033888cd564cf3073f99d1c6bbffdfcdfde4e5351b20d7689a14d7c0c060611594a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p168 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s168.OK f) :=
  refuteChunk s168 [] [0x11518245a3eb2850a41382dc16238441382dc16238434a053e29603f276c96629f14cb4e410c7086900ab1a3e5b424d16b5a24b28028ac4947607e50a01f14282ac2df2cacb7c1a03840e5850a07302b8159a40093026accd656a1403b284c0e26f240897a09f24f5,0x16932c81462d262539260dac8ef1e49bb0dc85be59041789de7041e120452060ad5958ed54766f60568a79e9e9034089bc8e102b2481a044bdc7ec13dc168970d3e3ed01d8df44a61d201d853e2992da1b08d765b43611aeda4029b1d8b52c30469c6901aecd742b8,0x103f1380e105b60c44138fc2d267a781f09ac1882e996d9a6a3b00c401f0f9cd274089fb0df45b625396309dee3c50a3498ba64d627034d40f8f417a0a30c0faf405933508ba64e069a81f1a8cd2c3e43928926c1c725062209c91c595a4252387b91491b20720811,0x11dcb4594282a203c81d89f2b1f2cf285077207640482a80ec2684779b181546fa27c8ee03608112df0a880fcd2c26b0628d5007625c3078d9009069901f564c7082df16f920208f384347c9c01945998610da66cc68616a85106de60e928c30504e1d83519a72086,0x10d90b109de29f36d93a89c04c41622044364d3e68f8b118522c42779bf49ae4cc408a0452068d538228487728ef46ab5189de4c90499325218811408a40ce084ef2648b10784b2b0bf82a80fa07b6a334b1656b264861fb012280415c0ac89882b848e3d4cb768e3,0x28d51dc9324792c1c3e401f9428b2b48613801542a26932430dec8091e11c209c01b235905982c4187477a4716563c16a582ac5887080558ee857c3be608b04477cd4b055a40d83a3be] (by decide +kernel) hn hp trivial
def s169 : State := ⟨[222,220,251,242,169,204,203,190,165,229,248,261,278],0x880000402300037880cd165cf207be99d1c6bbffcdadfde4f3359b20d7689a14d7c0d070610584a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p169 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s169.OK f) :=
  refuteChunk s169 [] [0x104981f9680ae403581a40685aa51334b02fe2a257a16a852407e61e935c5008095131c2122a80a3e71c10df45c85001b903407043840f08314f535951fc8784d2703b28ecd9e9fa1e13434f9000a344134872c0ac1db2c75a400742620b0412680a693a044bb84f9,0x168da37415aa3b1dc9c2120217c6a327fc5584a503a28ec772c3d0be01d9a5008a2e11b90b7c1880470ae07721951d806209ae9011cf81d0deca3b1492d01882b4050a01f40f6d0c509a8505446f651db49d6602a2049ac140e859e2cc0ea0dec4d725c8620784074,0x103cacccdd29f648e0a4c0fc29303f1f882f86e96a5b4391809c7471bd4d3f407e0552ca9a1af530bd34800e807d1e13d554289db48481f8154d2d0558f094284ce14282b40fa07b57a02b41265c8509a3bda4e29e03906c1a4e17a59834a1428d2859824700e4b30,0x104528291de3c240201f5a4cb2651d17b984a1956a0a010bac1b2056a4287604c80d902b5680a1248e242941039215c0240b9491c50981f40f68046a317b89701760b412e92387ec8271f393b4a0a2f7174144c9f636402b56663aa6a102b47848e30d501f96664a6,0x14fab0fd22a4d751da04566007e0d92cc076a29e68606091f0498038a011a3e3b02eb0ec00e85be0451b90558d0c1dcac740fca131d80e4142807e51d9b5da4eb335188ab077c6e4367a8503402a20ca284c120d1a50024051de6e41dc81f9a5818a69324294743b0,0x280451d3519a72c3d0c128e8b8ed2651da45456429f38402b4530a3b25d24554762c10c01bd815691515f06981202be26602ac156093] (by decide +kernel) hn hp trivial
def s170 : State := ⟨[252,220,251,242,169,204,203,190,165,229,248,261,278],0x8800004023000bb880cd177cf2173edbd1e6fbffdfedfde4e1351b20d77c9a14d7c0c0606105c4e0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p170 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s170.OK f) :=
  refuteChunk s170 [] [0x103f2cac4d06c857d1bc9a40ae40b081f809a26259535180ec0736a5a871c94b2b37901f8de4d2c14f3518de4d1736b9aec0f8afa51d1aec53ea3b1daa851414090481a028320a3b408acace1026802b34800aa4c959534e809a076595a84c0e26f240897a09de4f5,0x115920456400902f705903262882f728e87605be2f701f80f8a1c0c8352cb886cc14c81d9a747082dc06102b828d15c02b5c54d46379064cd76b404f416e06f02b8056823c32ab1d51da76c0ec4b814f9b30d980762df34b0d760561dab5195f46a6345351c126b1d,0x126ba045008e2236a1c10fd83b9477a355a8c4ef264a044fd88111dc93254143c2595b5185229154020ae012280415906c102207e25ca8e9438d392752cad6408111dc8ed4ddee4e5902010784a3a59002409ca6e42df0a456406fa14bac289de1aa1e13100e10d46,0x51aa3b91e4b070f9007e595a8512181b003f13a922a6f661f8af89980911df30458223be6a582ad22aa0a03e06a81262c427793a85888116148b109de6fd] (by decide +kernel) hn hp trivial
def s171 : State := ⟨[209,222,251,242,169,204,203,190,165,229,248,261,278],0x880000402308027880cf161cf283be98d1e6bbffdd9dfde4b22d9b2cd3689a14d7c29030610584a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p171 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s171.OK f) :=
  refuteChunk s171 [] [0x158eb44ce0ad13382863586a5b136b96f8a3618a2f717b81142ac6860ee547639603e284ce0a51b82b8a48dfc2804020f08bdc08a3e8a404bdc51b1dc8654784a262f706c15fe6cc3478a7c12627d599a47099a0773f62d005821aa37406b8784093048946d0124f9,0x115c3498e0a51b2f71758544d1f03bb068b8e7a90ad8ef84cb057154b51c0fac31484b498bdc1b028da340fd818d0488229a7414f2e3b5192124ba6930680fd8e3d0ca86c0a363a5382b4380ee3c20452c740fc07d15481f9a84d35382931100851b693b47ca364ab,0x13e734fc1227ce1c18584d92a3a0550244154c410451c14dc84bf69a1b9012290925d17087846e41df0239438d3b0d530c4dfc6e92558f09a9628025582a9a4e3b92f72cc14742b80d92010570396151242815a0910551ad41144ba0550ee457008e1de12e81543b9,0x1480a471474c41686178876a0ad0551fb0bdc70514cb51d238e4b5091b91a7207735a85e9008d3a7a9b4a07725ee59a9f39474d1a6189788d9ed1f69d86c91c63c237f349d4743b951d347c5243c237f349d4748f31dcb521a76091382b4e5a18c316a41f38096d48,0x12eb02b4a36b286a3b499a68a0014f02a947451b689135c0fa07b0550aa431607769382a8b848fc477ac415e851b69382a831607d03da84cbdc0aa689060987ab401c928e85700ad3723505a8e17b0398a65a4e3b861eabe831007269a1aa8099051479b4d1238d47,0x24e04089bf89c00aa59db49858890a725938147681128db0f80f85c76930ac9a8c7050488ab1022a3b620b0c476cb281c72470dc8a2669a06c0a36074] (by decide +kernel) hn hp trivial
def s172 : State := ⟨[214,251,242,169,204,203,190,165,229,248,261,278],0x880000402300423880cd160cf30736d899c0fbffdf8dbfe4a5051b20d368da14d7d09020610584a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p172 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s172.OK f) :=
  refuteChunk s172 [s167] [0x127582b41542ac37f0ae09d609005506a877207938402409d60771dc824cdac09140093ac570a3a2758f045586d60c70a7476280903b93e49f22c459582b4bdcd4814c824c9cc2c438293d5a906d66a302287721950448ed5022a3b3828ae09ea81103f146e7102fb,0x14088605462c416a31c2034c6f7620a01032470827a9bc876a1955931c1476aa3b493933147407e03d86a00ee4eb0488ab0e0a8113840ec81566cf049a8ed0220913840ea80a204d0cab0a1654d3a0484178e10d2671c34e832a6fe1d52bc415a1840480609a8c6cf,0x15959c20fd44c951302b4fc429927ac1785711620b1929cfe43b9048bd4432aa3103e0ab09f2a3a6a40244e105ee03e1c1566a4ea05517200eeb1551d3519a4c4cc6a413a9a6892751dacada4e7f26960ea8d9e0935998a78126b3336793ac0f64ef696024c0ee091,0x1366169010c804056acad6560934088ae1a8c7050c902b011cb2b3828ae10224f528db51944c701047a898e023b93e881dcfd43b647bb520e0ad4860ea8c5a8c7ec04793d4fa26d60c98ee5a8c7c13841fb0114f4238413d4de4d264718ee445cc251daafe811504b,0x105682acdfcb1d1d934800e80935188ee5a7429f049b09493a0510268ec8754d3a1d90ea94266f236b0ee43544e6049bd083544eb03bb1007642c16200ed8354e3d40081dc1264ef048ac547821b0382acc0d784ef04993bc7821b037f0b109ae8fa38282189c0903,0x12728698120a3a595b1012068112d228710085ee61a02b41263b55959c211a28110268ab0dc87080d01310126b2b5099bc80e28112ee13bc9ea3be15f1c2035080438413ac9d44cd15f28c457c1a03820ab14388110d51c11012b1d404a8ecdfcc4005581f877c2c1,0x1264a044772b30402352c772704593280077ca3a3821770360b2b] (by decide +kernel) hn hp ⟨p167 hn hp,trivial⟩
def s173 : State := ⟨[220,251,242,169,204,203,190,165,229,248,261,278],0x880000402300033880cd164cf2073e9991c6bbffcd8dfde4e1351b20d7689a14d7c0c060610584a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p173 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s173.OK f) :=
  refuteChunk s173 [s169,s168,s170] [0x150e1c209d43b003f1c10b84d2c2e10ec1474e4a6202cace104ef6201c1142628e1ca0a39680c4136f34e5a68b406939b5cdc8d465a01b7811ea313661708b843b02580ee411e6e45902c4053c0931dc9c20df481158a9c20dc870825c9b903544ef1e113d67102fb,0x116213bd0226f6408824c5884ef26b9c209ca3b8715a8391c6a1403e93e5ea65bb4718ee50224c46988ed54288ef37d13e47701b048a9be8570a2626223bd8363b90c5b51922a4c94088ee5a96afa5050f085828041e10f089923b92f713bc564b2b05528c40fca3a,0x12ee02b415a7f22f71c210140ad2d90a645088114051c20bb84f90c90640b64a3a0c806291c629e249b48094e29f0388ed566629e0391bd8de48112f72cac9d6c11277a8516566f648a9c20998090039b0fd3ea3b515182ac77c09313da045a960ab48ab0747841b2,0x338a9c48b1057c1b21620af85882c11e102b0dfa4ba1608f08dfa2be2f706c89ae9030550f08bdc3b815c17b8564b3338424289ac18a38424709c019451d0f089883b815c2c7476a2990c11c210223b127c9ba4314182] (by decide +kernel) hn hp ⟨p169 hn hp,p168 hn hp,p170 hn hp,trivial⟩
def s174 : State := ⟨[212,251,242,169,204,203,190,165,229,248,261,278],0x880000402301023880cd560cf613379899c0fbffcdbdade6bc055b21db689e14d7c0c020610584a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p174 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s174.OK f) :=
  refuteChunk s174 [] [0x15958f0944c7084021f4494e2b85998ae0114b3315c023c5583b938282449ae7050d80ec45643c215f135d656a26402249c36009140492e9a5a2781df01f8e1007d518a8980fa3c237d02454762ac36b0ae03402c425f82451f83b8048822877c6fa15c310524e4f9,0x103aa8ecd8ad392622cd45320916a38ae032ad3b03f23740e26c22dd8beda6880415606543640ad1dc06c07708f825d1c145f61b00551c14328d242538a7cfc41661da8a7c1210576968241a8e07d17da3a8fd807c253abf87102a217db519a723b9382946c988d46,0x2a3a2eb146d4745d625c146d2383b517d9f88532aff51881d5a8e29903f3518120c413f90ed56803b96a0b47c32a80469a124e0a2d1f1563105a762fb0d906c05f6c31] (by decide +kernel) hn hp trivial
def s175 : State := ⟨[246,220,95,259,242,169,204,203,190,165,229,248,261,278],0x200000000880000220a80000482322011988ced446f3233dd9d2cebbffdecfffe4e5153f20d740ba14d5c2c060611514a0a01010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p175 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s175.OK f) :=
  refuteChunk s175 [] [0x140493e499207982f0211e9e07e2d10ef83087c424c01f899c49803f01f00f207c03cb448304d435050a69a8ce3282f064010c6f382f1bc877d04e0c8412c0fc4c71564138304d2903e2c9815a7086a31339a8c3ad1561c912187241d8201094ed4615c2025c8c4f5,0x13f623dcdf44ce6a30a6412627b37213e50227ca2e5352da8c29638e93bd01280137997a09cab2b51da85074a8013922c2815a4ef400a431a8cd460c21b8415a07668f821966a079156063187e4ef0c61bf5a864c903f01da0bd05e15941780f83be0c530fc10c6fd,0x103f0e8da404c938413bda8c6f24089f68308d3a2e5013053607325c34a1a8c29f595b46d0226e4277a0442c04986a5b51852c71d6a5b51853eb265958a5c3408013f61c90e106af25393250225e8277a8ed87e3a3619a044dfab2b37d1325a8c29927cb518de4811,0x12db09ed2062c12779bf47842ac0551c212188116a317b8760e4638ea471428d2026202a8df44f90d80ed45583a51da8ab0dfa18a408a04499cd354088f08e2c72471c13810225ee26628c502304e0b70590e105ca3840a7c5324f937d17b9a8c2ac408b518bdcd42,0x50224cc37b13bda8c071] (by decide +kernel) hn hp trivial
def s176 : State := ⟨[220,95,259,242,169,204,203,190,165,229,248,261,278],0x200000000880000200a80000482322011980ce9446f2233cd992cebbffce8fffe4e1153f20d740ba14d5c2c060610504a0a01010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p176 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s176.OK f) :=
  refuteChunk s176 [s175] [0x16a30ea1424d466a135185710516a5822923890a03f1ba5a404c40552428e3aafa3748e89a8c4ba6a312c07723c21d101d8784d46267242815a7080450f085707084051bf431470868d129ce3a28a1e13cdc53c6d64600e887840ad2621c74582a3b40897709f22fb,0x12d70609a682c1262349cbb8d0d2670ae0564a0e1561c589c02b851d02b05701b215c02b05701b2160b91877c6fd275a454564909160a850304d466a30b054768116a30ab03640ad6a30a881044b86a30ae186218d2671311a8cd4b0452828570a1c4022c98570388,0x14088ac85588113792898bdc0936941bc8e10b402649420320d1b264a044dc84f9408a898bdc2960be2cac15a8c0267351853e9095959c74e10a1c056a0283204a71c8131094e4c90bd351902280427ca8eda8c4ce38420287742960450eb415a2ac4049771c903b1,0x138e8f09a8c5e86a334d4570b2604513d585038c264b4b41540ad1e11325a5b054360ac41180d20267391853c6c15882301a8c29f50a13d4e3a70859594227103b82f70f0815408c1dc0ee0bdc3c20550ae05644e038b0f08bb818a03830fc0e61900479f2810c6fa,0x522a2b272328e80f24c93f61c20fd80aa61fb50d476a1440896f07846f682a1bc9a506d61cb2870b88d47595412876a09314b35194764eb] (by decide +kernel) hn hp ⟨p175 hn hp,trivial⟩
def s177 : State := ⟨[208,95,259,242,169,204,203,190,165,229,248,261,278],0x200000000880000200a80000482330001982ced402f323345892ccbbffde8dfce5e00d1f71d768ba14d5c68020610504a0a01010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p177 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s177.OK f) :=
  refuteChunk s177 [] [0x12df06990222fb37e9c909de3c21e08ed5a8c4cc40886a98526fd06913bc5440d1400b5187844ef1e4946c3322a237f02acd5e4b31d23cd5a402a369f34700fcb2b4008ec4970d465130244e1092727a92e07840864020ac901251b4020ac81584f5069349c364a3b,0x106928207823be17d9b3da820d238b1bf43546fe1dca0460bc2991dc02b10220aa06902b09ea4ef2758348364d3403a417965691c69612ad2383b96960f08a364ef068b49ce104ef17da0452144ba06913d499c6fd05506c09de81137e946ce3a4ef2df0ee412671d,0xb0cc9de093400946c78451b17d93bd002b0928da004544d46266a47187e508408946c7924ef1e11c90a362fb696a8e8762d46509249c7841b237e9c05a8cd462670f0476a3be] (by decide +kernel) hn hp trivial
def s178 : State := ⟨[209,95,259,242,169,204,203,190,165,229,248,261,278],0x200000000880000200a80000482328001988ceb402f2a33c5892eabbffde8dfde4a02d1f2cd7e1ba14d7c28020610504a0a01010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p178 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s178.OK f) :=
  refuteChunk s178 [] [0x116082a89de6fd27013a87823b51511b905580901562470b7c3c92779bf47844eb15920445700ad1dcaca9a4ea140472471a50d200390e58784a1415c247015a90a15902b4dd23c21cd0f0811490905696f877c2b8154b4e40ec39247702b477209351d93e45f61e4,0x13828ab10222b20488ab10221aa03eb0a40fc07d049ac985242866a31bd947681127c8ab10227f21daa8ec15a2b869402445700ad0550ee4e0a4d727c946cdec4ef27282416564ef0d520456200931dc1bc9a50093379022815ad2c14f824d64ca3b59593bc9d63c2,0x137b13a965651b4088b04a365e815f13ac5f66e413d8dbc2f65b136112ac7063b5382b92d238a3b37e93385706cf0399bf457009156f8244564e4b] (by decide +kernel) hn hp trivial
def s179 : State := ⟨[220,108,259,242,169,204,203,190,165,229,248,261,278],0x100000000440000980100402360011980cc1456f2033dd992cebbffcecffce4e3153fa0d750ba14d5c2c060618504a0a01018800004003000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p179 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s179.OK f) :=
  refuteChunk s179 [] [0x140493bda7c04f71501ec7624b868906c877cb2637e93d50227242701c58bdca3a3720ab0e2c18a2f70a6c99cd2014f82b5a84b3e693a044dfa1924052c80e3a0ad404b49dc545ee59028ec9d61b215c13ad66a09337e8b04e3aafa04982b4dfab202ee06c87842fb,0x13793519a5029f595b4a10226e4277a0444c804f24c352da8e29638eac99a96d2035db51853eb2b14b86810227243841abc53e9092539fc90225e8277a8ed640d461df34a075a71d59034a5620d202671c7415a1b238430fc10c4ef69b0f249ded3e15c344876c7c9,0x11da8a8076a2a037e862902281126734d50223c238b2cc1a503b95958241a68b2b277a044decd461dc824d6564ef51d9c90e105ee6a30ab1022d462f735080fc3a36901324e104ef6a31bc90227da68bac14d865ca6898241a50b1014c9f2453607325c34a0d4c7c0,0x11e11bda0a06f250e415164cc256a58a5899cd4651d93ace3a71d4021758bac3c2264932478480469682a80fc29e3d3ab751c4072588348053e27004501347709da0d0413964ca3a05502b4e3a70827aacaca108116a32cc164c4ef37e8f08154708408b518bdc1b0,0x40f24c93f61c20fd80aa61fb50d476811] (by decide +kernel) hn hp trivial
def s180 : State := ⟨[264,259,242,169,204,203,190,165,229,248,261,278],0x88000048a3200419b0cc140af24334f897ecbbffce9dfce4a4051b20d340bb54d5c29030618504a4a41010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p180 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s180.OK f) :=
  refuteChunk s180 [] [0x169a8ef89f20ad2e80ae144c3b951d9c1478429214313bca368110ca0791a50b3051da025a4ea3b1608ac83145c005602a947651b06928c410c1942750a8032851b06924709cca26408a4716601941592025a683c26a328ec35419427c82a89cc4d21e10ed819ad33,0x1066b4a0bac2b83840ef85300ad5900bec15491c3f91f4499c7d126701f852c1e469d02285643be15c0aa432881128da898a365083f90ea83543c20ca1bf4a362b850417589cc09326b8f08fe451b2730f085f61942f10ef057019028d9bbd23880428d92cc95c2a9,0x169a0e5965690a38412845240ac24c1f45a4e08a055242899c6d60451bf50220d216086c87843be37e8ec41563c20430b041a4a3b2840ae0558b2b2732cc011c08a37f0ee450c0ac277b49c5321aa40882a96602c115c0ee45822b80d70f085700ac51d9bf41a451b,0x13720ab1a7491c51da0441140864089b900fc29e40893e45588111e102a85707f215c022815a0aa1dc9c149f251b0f21b2099c3c2595a04475c2c117d9398dfa0d124d0ae16562fb2731c21a983b536b0e8477c2b805505cc1543a97ac9f45a4e91c27ca0441144ce,0x12671fc9238a3b0f213392146d60451bf54764ce4851bf41180891562044a362be513146ca107f21d506a87844d736417b8a102c126b86a8dc850817d87910224d7160ac810225080f2146c3286fd277acaca3651b1548648dec6f604813989ae2fb2ee135d0224f9,0x229f13d0bed42891c27328ec15ab2b384349c0d80ab6a1b4e8fa26d60568224dc85ab14912fda7408a] (by decide +kernel) hn hp trivial
def s181 : State := ⟨[95,259,242,169,204,203,190,165,229,248,261,278],0x200000000880000200a80000482320001980ce9402f223345892c8bbffce8dfce4a0051f20d740ba14d5c28020610504a0a01010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p181 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s181.OK f) :=
  refuteChunk s181 [s177,s178,s176] [0x10c2202432480169a8a8810cd4627793a815a3c20f22cad22a50828d9be85464ea0f230fc9de51b595b8d5a8cc1d160934415a8043723508784c3f4fa9b90120c3f6a30f09852d342f738d45820ad5959fa853c1aa4eb81dcdac09360e8f089de81137ece267100cd,0x10f21b20582b331db135d02251b59007903405ee27282b43c84d1055249d008a3a1da146c3c81b06a30ec89de19440493bc308d3a1dc81f9e84c3f4009bf8dfc4ef25a352c9704d21e12cac77c8090431bf80fa0931512004b844d2277860810c07e2779c14a36d43,0x14851c203c87082700f083c8d4615c1bf547681103f02ac5580ad1dc8ab0daca3a15924550121a048e06a8e3a91c2f40b041583ba37eacacde45ee0268e1c126e475959bf41144e615c28e90223c9049a8e98685ee38b34e81224eb37928ec5f651b9c51b4d24e804,0x103996ac52505b2eb02293ce9c912705dcdc85b13720a30fe44bf2d592e87701aa05506a0fd83b10498e94974d2738402b5238a3b0f21c212062fb362a40da5814b61f0d5da248cd03e0eb43c870815902252382ac25386c050c4f54850a18350d46048822857008a,0x43540aa5890bec53c4f5056acada86b3e15906a81563a5043350da58c2925fa428dac7080568a6428e177] (by decide +kernel) hn hp ⟨p177 hn hp,p178 hn hp,p176 hn hp,trivial⟩
def s182 : State := ⟨[191,117,271,242,169,204,203,190,165,229,248,261,278],0x800200002000880a20e023802c1880ce1610fa23341f98ccbbffcebface4a52d9fa0d3c69abed5c280a1610504202a18101800c0000020⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p182 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s182.OK f) :=
  refuteChunk s182 [] [0x17a802100fa7ec6851701640a2617d86c10082b2275834963e4bf6938ee45649093f91758126d0d2eb0ee45400ad0ca81f4e0a2fb25981f0558d202670225c7a0ad26b946c3602a21de2010564084693a898dfc0ab0d8146cdfc1b028d866432a51b27a834819ad4d,0x113d81f544c2fb04202b435c51b03e0a5897019917d8ac81a451b71701d9a74d4b0449c75a8c0890432cd815a51b27a81f166c19528d93d5a4029f0498e6942871d04481f032ad4b269024c7440890569b2896018d6a31720e0a4d728d8bec3500ad3f91fc899251b,0x136f12fc5441b05051f881084ce03e8ef82cc1640421c20a362b23f90211a96b3628d93d45f6e3c28d8bec5f61994718655a7408405602a83600cd50e1bdc99cc2538eac7ce3a1952758245a760890432cd8a3607e03e2898332b3628d86545f6a261dd1bb05f69d0,0x86a015a7f215101f8fa26de4798f0815a07d3f917407746bb0430210fd8d3926212e0fd819917db4e49881996960609a4ea3a17d946d3b427e] (by decide +kernel) hn hp trivial
def s183 : State := ⟨[97,257,271,242,169,204,203,190,165,229,248,261,278],0x800200002020000808802204223220c1890cef418f22b351f98ecbbffce9face6a00d1b20db60fa16fdc8a02061058622281810000022000010⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p183 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s183.OK f) :=
  refuteChunk s183 [] [0x10ca02ad1b40ac1e10245c8c2fb51d13d49de0d20d935354742fb06681e8dfc2a30c586250228112668ed49f20aa27c8ab124ed330550ab0e086fe27c8ee524e80914e834819a07b0c803483284f938217b8bd00ad26b86049d44bf2e40ee47723bc59b0ab00fc51b,0x127c93d4dec2fb40082ac3c88d905593d522a6d64861420e10b1a1c612e012291506681f89d62c158a87907723a817d823de9e194513034987a07e37f0ab1012d34408ac80de46f61dc93d56402fb3790790e4850824681f5a14b333792c8164090c46893a81223c2,0x136b2010bac2a2036863121850837d0a887723b51db06a10080d161382a836009169a0a8c19a8090480ee85301951512c80154d2937f1bf45442ac51d35307520d236b024c29e3b6160accc7624f517d8b04772d270f203352184cd049a355a820913643918de4190,0x127a9bc85f67f226b85fc15427a7a881ed66ca26376062c7724d714f28e8360b36048a044a101890448698340b3615494205f63c21609bd85f64f536782ac12609147193249f219917d834419ab364089c905f69fe2ce9a787720ab0f2133477c04d16082ad22a4f5,0x24f527781dd022a26277a0440f6f4f599acd96346b227a86640f6b3369630c52383be59b2471a1827a59b1c20e08a3a408acd9a9a4f9] (by decide +kernel) hn hp trivial
def s184 : State := ⟨[217,271,242,169,204,203,190,165,229,248,261,278],0x8802204023000c18a0ce1610f223b43f98ccbbffce9dace4a3ad1b20db709a16d5c2a22061050420281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p184 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s184.OK f) :=
  refuteChunk s184 [] [0x1687824c0f8d3459b131c35007d392024457c3c226b935c57c1ae05693443281aa69634d43246c182e92cc784b3e59f13449663a32661b04126d2761aa7d4d9e4c703f1bf49982c10d50ef899ad391510f0986a6f64fa82410086c30d50ee98524cd277946d022d4d,0x10d00638d9e0932840becd820930ca1bd815a0937a8024c0fa4ef5090790decd340d802b566c1b0693879122a1b0056b4d07841b0693a8e9a723a83708a400fc6c80480f08f844cc1e10af812090103ea8e8328c2504981f04bea3a0f206c015a6c10481ab015a075,0x11591c14a362fb275024455870537b30fd62a6f70ca021811808659b1bdc5f6b3628d93bda7290137e824d87e29b03b86c166c92761f8241866d270f206c00f625f03bb094126c3f59b27aca106cf03f1720d9e093367824034c07769a1c909ae3c20ca02b4ddeb3e,0x127013307848cd2688ef8dae38703e28e83284ef17d9c914741e40f206c015a1b00f202450083c20f206c0dfa19451d34d166c6cf26601f83c87241df01f87642c10f202ac126b0f37b024cd941a604801f00eec2926693bca3681136a0790dec9270f20f08dfa4bf,0x128d9c14decc3f1e120101124cd27781f8dfac3f03e86c166c92761f8680120c3337b06c01268e361281dcdaca3a59b27aca106cf26606a815807c055b49c3282be0ca2cd815a50817d8ec07506f615128e80f86fd4669bf4d824b31cfa7d40fc07d47d01f4e484e0,0x524e1b00488f0834c29e26ba8e8360b36048a04567c5c80d30beca1007d26ba04524e4ea2778bed64090c3829bbc3c81b239213a8564b36] (by decide +kernel) hn hp trivial
def s185 : State := ⟨[257,271,242,169,204,203,190,165,229,248,261,278],0x8802204023220c1890ced418f223351f98ecbbffce9face6a00d1b20d360ba16d5c8a02061050622281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p185 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s185.OK f) :=
  refuteChunk s185 [s183] [0x10669c9099a0cd38ea04476c1aa06686c819a07261483340eec1d1daa04499a4f94938ab10224f9359135c3162c10560ab1a4c7ec3740ee415418b26b8bed66c81127ab534360705159135c1562fb06902a89f24ce14d8e7c1580ab06913d50220cd7ac81f8a36a09,0x127506c81a481115f0ab0154d4d36b8e7c1540796a081f4fd44be0d912e47840aa6a6a8e89f22fb26486c16807f2368a0445244b32671b28fd83a40d80a792184f50691c1450c4b41dc85fce0a28603e81eda9a1b0693a8e90222fb40886c168029115020454740d2,0x137e81dda9a4f517d9bb0a100d16a6b4b012607759b0bec1a217f0488eb41560cd04883449ae07e27c9c909d60ab6a5a04457c2ac0559bc92060ab3843505a488f34089bf9a4e811055a8e83c86ec2841c04a1008626b245452e09148a9c20e0291551d0bec1a20cd,0x128d93e4582e3d59b1c91a9a3b5717824ca360cd717b0d4dacd13408acd8a3651b3828349a9a81127a93d49de2fb59b01dc9ea0cd493acd83600d251d0bed474b3627aacd8156d1a3920f089ea2fb16086b9a9ad270f2033522a51b1594e20dde0640bd9b58e024ef,0x135d946cdfce47066946ce0a2a34938f249d41b20690ee49f2d3351d0beda664f928da8e9c96c3d71d1aec304d4159b01f40f670528db44924e5b603d8e8da248092671c14a360ab3668ec41582c1382833415651b1e1135ca3651b382834819a3b126738f5a9a0ad,0x47844cd27c9aec9900d1066946cdaed35] (by decide +kernel) hn hp ⟨p183 hn hp,trivial⟩
def s186 : State := ⟨[157,271,242,169,204,203,190,165,229,248,261,278],0x808a02206023000c1880ce1430f223341d98cebbffce9deee4a20d3b20db40ba16d5d0a0e0610524212c1830081000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p186 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s186.OK f) :=
  refuteChunk s186 [] [0x128d93805827046a193bc5822b20d906c0e4851b37e834541007e14b821855807e03e02ac9f2809384240d44c7248b11b585584bf0d50224158d4348e0ec4e1080448e022410c2ac6a5a47184ed4b0d934a52384f940486c90082b26a182b05640ab28db5345f60cd,0x11d413250125d359b06805f64ea0d814205f690c82d81f1a964ef1df0af87742fb28d9c90dec801055a8e8e4851b68786080e807e28d8ef81566fd16086b8a366fd2639b783641a6154a0249de1e46a68ee015451b6a19c203500ad4048ac89f2b36382350cdfa0d1,0x1404971dc5407116086c166c9152840bec970b300a501f09de3be1dd0beca3672437b07900fc4b81df0e3c57c1a60561c90dfa6cf0c80648de40ad40494216403be50e1bf547470837e82b43246fd37e97b877472438e9b3c98e2be03f01f03500ab277946c5f64ea,0x1044a024de451b6a1a40ce105dc055b52ce48b3e1d8a42967c90a38402b4156d4d362a40da2490346b20114743ad48e0ab1a9a80928d8becd8207e1cb82acd9e1900c91bc815a4ef404a02455880a37e8648dc85080569c9077c71d367931c1564ef28db4b10084c9,0x4bd00ab6a59c909c091c15902ac77c6f2156202476c2b2] (by decide +kernel) hn hp trivial
def s187 : State := ⟨[227,242,169,204,203,190,165,229,248,261,278],0x880000402300001a80cc1400f223343992cc3bffd68dbce4f2053b20d3429a14d5c080a0e1050420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p187 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s187.OK f) :=
  refuteChunk s187 [s161,s160] [0x16a38664ff251b6209bf587e0d16938244dac0ab3fcb51966c09105602a89cc0ac05506c836070859586a81220ac0550dfc10436f1d09f241220aa0cc8654a36b205131b59a8c3b9055946d88209369631000eed27693866432ab2b0488344a101e49c48bee710d4d,0x128430fcdec508066acacd841990499fe4a36a2636b2cf8bdc2ac6a31b0c53207e1d9283894e0773640ee47643b936781dc126f4868901dd882f423678ee499a3b91d8824da76d2914d81f80fc079049b4b00eed46049b4b43321955958244a107160489c216566c2,0x160c9c75a400aa05689e476cd2038eacd9a8c4ce3841fb0ba0a1c6a3024d66c9da0c22cd96560ad0d835181264ce59b1c74e104d205586a94108042733064126b2a0481c75a8c08e6a302b5a76b361592caca36b2b0d802b0e3a70862006c1a761aa05602aca360cd,0x138402ac154c3f1d807901540ad0691bd8a363ba2670e907203840f230d185105037eb50d66c0ac50e0b0477c0ab0f2146cff2d4615902b4fd85d06a302416803900451aec120d0a60ead0166ca1c7a12cd81541b003b2c4015ab2a38e9c75656b2a0568f08772093,0x52023b128d9b58e101e417d8ac835070827c9c20bd0d39690310567c2c10568bece084ab1608ac815a70805530fd882c353820344e2cd486938230a36d27150347123890a6939c205820d105583349f27f937b146c7742c17150b05a8c1e458809d87083b0] (by decide +kernel) hn hp ⟨p161 hn hp,p160 hn hp,trivial⟩
def s188 : State := ⟨[251,242,169,204,203,190,165,229,248,261,278],0x880000402300023880cd160cf203369891c0bbffcd8dade4a0051b20d3689a14d7c08020610584a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p188 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s188.OK f) :=
  refuteChunk s188 [s174,s172,s173,s171] [0x151d2899e82708620aced3d68fc37eb50ce1015f620a3f0dfa4cc69a0ed85249db4fab0fd24e1a803e85d5a42c41493b0747842c437e93bce1004c25282ac77cc331510ef857c0901df0ef85820ab37eb0fda6a07e369ad001264ef28da0467160cd9c54e267101e4,0x13840b1015881136b0b11424d2d048b4991de2c437e938147681128d9bf47842c43841380a369271591bf566051b35e135c9500910d40681a90056380b9283501a038081dcdfa2c427527ac53e6f661f93bc3600aa160b49da4c6f669a17b8dec9150d802a8582d27,0x161f9b30972b4004993bcdc807d26634d122a6fd1e130749c0c3326624714743c22f4068057c4d715f02403280ad05682a89de3b605601c415409137906b9a689151c785ec0fa4cc48e28e85882c11e11bf56568110668f094246fd48a9330e102c4693a40c5884c7,0x140513989603b60d428e835009169a1b590222c451d92e80f21a81e128e922a6fd0bb8b10dfc6f237d0ae165680425f82449d470837e8b107788f82751c20350b2b0488ab0e0a6f661f9bd81122c10d90f081184ef61a9b3d87e4a0038024cdfa4cc15f12e01220ab,0x13820f08558a1361313ad206a1358a82ad0126f2160b5209ae80a693ac54dfc2c148aa84c97e2b20488ab18684e00568b049d6811379146d1e60aa] (by decide +kernel) hn hp ⟨p174 hn hp,p172 hn hp,p173 hn hp,p171 hn hp,trivial⟩
def s189 : State := ⟨[207,242,169,204,203,190,165,229,248,261,278],0x880000402320001880cc1400f203341890ca3bffc58dac66a0171b30d3429a15ddc8802061050420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p189 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s189.OK f) :=
  refuteChunk s189 [s154,s156,s155] [0x138b0bf831c4d236d9b3c0943b94f42cd4762d2c1dc93485822b81d8864031c5e817f06209a4d1f38b063941a3b926923685244d21608ae09a418e15602b05584cd2f40bf8158b0525c82b057018a4050a181582b825f02083204cd15c0639a6807a9c54e267103be,0x115c02b01540762f4285ce2c80a4051c041580aa38e934876a49e26916ec1580aa27c8a489a4d4d26902b01542c115c0ae05460aa5950ec49a42c169382b0772d2c1dc8b04e3a71638e8ed415618e37f0ee472ca0e0c103485704f920a87909a42ac38b0348de40d0,0x13710240bc4a3a38402a855807e14f8ed40fc6e4266928144c4cd3720790e2c4d668fac983c82ac0479b889aca3a0c80638e084ea05534c49d40aa15616901542b803f01ec3c80d051313a83245ee03d0b049f218638b0b045702b84051be85700ac0550b045702c1,0x97a01a0a2626b02a8570a1c0c71c583c8a263f20ae0bc4a1c0c801dc1542ac50e17a09a46fd0682cf83c818a15c3519a3eb262750791a6429e] (by decide +kernel) hn hp ⟨p154 hn hp,p156 hn hp,p155 hn hp,trivial⟩
def s190 : State := ⟨[271,242,169,204,203,190,165,229,248,261,278],0x8802204023000c1880ce1410f223341d98ccbbffce9dace4a00d1b20d3409a16d5c0802061050420281810000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p190 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s190.OK f) :=
  refuteChunk s190 [s182,s186,s184,s185] [0x15959c14e3a4f50668bec55870558a82b4a36d2751d06a830451b69c86a81a4d2725c0a441042ac1590a7cd84b3e044acd8a367bb25f8634a362fb60da011a4c5b428d834819a08603f12fc9ea8040668bec10c29927a83345f60ad28db49da724d769613e5022a3b,0x11590ab1a9a5e80d80ed09a4d0d37b0b0478418d619822411807668fb47c10c3be37b349d4422fb28d82a81a22fb28d833435c07e693ac75a5a18d14f82101a40cd0d413ac9aed270d50ac85584d206682ace3aa261db033410caf125d134966a4f54022c1c0fc193,0x127013d436070427a83343606f61db1380dfa51b0d90791a9a0d259006c8e48d4d28d9bf81224d738414205640cd17d946cdbc705384146c5f64f925f8eb41086d71dc06c078407e03e92fd24e4f91591395a5219560da49d0081e41db022497e1a868e306d0084f9,0xce2e7153899c41bb09ca4eb0c806981a4c40277824c588d4627a823166c51b] (by decide +kernel) hn hp ⟨p182 hn hp,p186 hn hp,p184 hn hp,p185 hn hp,trivial⟩
def s191 : State := ⟨[191,222,223,220,246,169,204,203,190,165,229,248,261,278],0x880000602300017888c05678b302bff8c1e6bfffc72ffce5f537bf29c7e29a19d5c2d87960141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p191 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s191.OK f) :=
  refuteChunk s191 [] [0x10388a7de843b541602b5c9806b2db1751c7c0710352ca9a8e81c6930f09c5817c48497281546e92e506c815a08b04516f87846e92549b7832a29137481910581b04023d4cdd207e37482a9c7829f0c69b885264ce6a397b90386e903f34b52124ce2f7349923890a,0x10550a4415a5d614faca831ad4725c246c75a7fa0be1ba4784c1b1e102a878482c14b1f187841b040e20500fc6e92670f087840aa484933921281c40a349a0bc5be489244815a3aa7271b88d84d47402393053228e37486c0d7607113d96d8752d46509a84c97e7c6,0x23b50498a7cb9491205520509886de40a1310dae6e22e50a383640ad71e0f08dd23b5618b5189883c23e50a5983c29f056a42542817c] (by decide +kernel) hn hp trivial
def s192 : State := ⟨[95,227,223,220,246,169,204,203,190,165,229,248,261,278],0x20000000080000022088000048a382013a88c2d448b3223fbbc1cebfffd64ffde5f717bf2187e2ba10d5c0c8e8e0141420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p192 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s192.OK f) :=
  refuteChunk s192 [] [0x140e2031666b1047796b5a523a915c1bb09f31610caac40dde4ce039351d66c6fd27024240e4d4758528211e64ac6a38a6c10cb2614ca030304086694a3cc752199049a404dd829b6a3a050dc84ef69b2cd91b491c40617a1a5a29f72501c925a6fd59b20b015a0ac,0x182893bc5364a061993bc2ef16137113e47920930489bf4126b051c601e42eec3d1328a7c532d4659f1ba09c03c93f60a6c0ea8e803930f47924f91609fb0dae5e80bbb0f1058b3637e85dd5e8c1b03881b475292d03584fc8fc3671b9acad1c229914805a00c882c,0x140612b07924bd47c12f5a404bd0c696c568082c68fab7c53e5a43e73480d766e9264a0b0db680c04227fd0189f57a88e22096bf94061b510586cd35a0a7c0f84bd69c93807923a961eacd88de29b1d4b92079291c6a1974cf9c0695880f249de6e81608f091f43c9,0x11592470b7c3be15c12fc0d41b2264bd64dc237b14da030992d2936f0244752f592460a64d984820c2021923882c5942471a8c8ea366a471018c0536527d50586cd48e20309304b824106652383c968920b11d46e84161b6d1784ac2701aa10080866a31aed5ba4ac,0x15760218dd219525e9bb0dd829b0c20219e8829b2ea13385364ef366865453e4ce6a3969053618472505902ee1916a38f24d606e972635189deb2b6189381058d1f48e246c792181049b4c8b7c6ec26493bce083c214606c012082c37e93e45583c2154a070122814,0x10551bb10286ec270175164006a57602193ae3a9] (by decide +kernel) hn hp trivial
def s193 : State := ⟨[227,223,220,246,169,204,203,190,165,229,248,261,278],0x880000402300013a88c05448b3223fbbc1cebfffd64ffde5f717bb2187629a10d5c0c8e8e0141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p193 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s193.OK f) :=
  refuteChunk s193 [s192] [0x10b981cc0e2093048acf89de3a1348015c2b616746f9fc62cac0d270131c5824c73f89b5c2ea7ec35d89e42deb1015c0a7d66c4ef05682b099cd3f82f246c35491b277b0f05363a97240f25a865b55881fc49de2c13f88a6c126b3647d1bb10281b23820f0a710d4d,0x13f60e501561b0015929c310d3961e9bb184a175264acd899229f056b4b566ac1913f0e2015ad2d14cb8b80e2aec72638f0510b364062cada5a81c14da07010c3a90c220105326cc03f30705361840559c109de0aa71e0e50dbc6e82f406c9a6805727005bc98ec1b,0x105541383086ec2479ade0a28043e4b50c93c27b03e1aec5205bb8288e0dc9007d68f9b3030849e40630fc97a0ad6a1927853e4c93e0a071008d463e0b5190187c940e2031a8c7c12e392f4752d27056b930d603a905582a8d60e4c6a3309562029f0551b303100ad,0x114f93bc15a08c0c9202966cd47693acd815a0ab612b9289283a11e48a6c532d460559fc43640ab27030f10184ce4162c40fe26e882f17358388ea14681c831229b8b291f5e6ae27019931c0f8b2637438e898ed341e48a40dd808647d02b4156d460552c405326ec,0x104792fc7926ec1d49c107844e01e10f0a2c806225a93807844a30318f245884e60561fc4582b3641602b583c0902702070bdc81c7a11b584f20ad0b7ac400e60586a3b0780b004c13c89d9a8ed202648a6c5702a947b824cf7090903902400e229f1609b5c4f2175,0x8b058664d71dd02ac1543c21e102ac1544f90551bb09c06e937481f5a405c226745949c0b2648da4482c8ae11d493389de37e] (by decide +kernel) hn hp ⟨p192 hn hp,trivial⟩
def s194 : State := ⟨[222,223,220,246,169,204,203,190,165,229,248,261,278],0x880000402300017888c05458b302bff8c1c6bfffc72ffce5f5179b21c7609a10d5c0d87860141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p194 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s194.OK f) :=
  refuteChunk s194 [s191] [0x12d217082dc3911620e215de8e32db169015a09314f8e40b6c28624981ada4e0ac0358ea40fc0ac2470ed81587a014f81c4b6c80a03986a8158af40279b5815806b47186a876c0ac59816d90146fd1e101f45823c20c016900fc5b60358ed8158d4d7262424bb84f9,0x1480b4d47841b26942d003645ca16086c8784d33374a3dd6083a41daa38c0c83a81609ba457091b2ee34a11ee1882ee0ed523870426bb5310287046a61c1078418a6a601f052291240a0b047842c11e10b04784070035b49cdde4ba1db0e4053e3b60c106c8b84b2a,0x11e1415c99c27d0c481f56346e86129af02fe06846d06c0b8429f1da81f4b9a1b21e4ac9476a07d3e296c4b7829f03e9ba030449248186c9a84d422ea0ed5a66a135a002103647046139ba40fc6e903d0ea40f43a83821339a4ca315a0019053291c480b4d4784d33,0x103981c8dae2c11e4a3e80e4093374a42815a0ab6a6974c15491250a177015491b16212281545cd26602a80f891b4893d5015491b40e2010dd01b07ac8f24782d3f3df1b510584ac0c6bd4c97a7a603e347c7927040568b1146338840e201035cc3f2f70a7c108704,0x60bc3b62ea0f241262c426b82ac76cd4641635193fe6e8049a4712146e9] (by decide +kernel) hn hp ⟨p191 hn hp,trivial⟩
def s195 : State := ⟨[207,223,220,246,169,204,203,190,165,229,248,261,278],0x880000402320013888c85448b3223fb8c1cebfffc70ffc27f5979b21c7629a11ddc8c86860141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p195 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s195.OK f) :=
  refuteChunk s195 [] [0x125f240c3603c24022d003600914818b043600721df392897007e0d80b0495007e48186c078429f14c8ed5028b3e4050ab0dc83c204981d453e190056b535a664c446889e8bd04b50561bf496a0ac1e10a7da7e08a25ab424784c2740a1f447324c94051b905884f9,0x11c4133a2ca4cc1df1f20de480a269062876cb334010b0499b1654711bad0042c1266a431a246ec6992ccc5823be6a68ef89989030d90b1015a4b41608f08dd21b25a00b052180821562ca87840827ac9f85a183a83f08a4d2183a10caa031680f59160b49d40048c,0x15998b04784d4d0c481f475ab361e1389c332a1403d9bc967c0ab6a3b4c967c6f24010b050183ad0d90b101564d603b1324ff4b330b201f80ea7ec3f60571428b3e26893245880aa59f202899829f59f3931a343b559f285166cb3338205e0752b3359a8e544fe3a9,0x11d6a40c0c05d33f60ed415a0ab2f40a781542c171a8ed412680a0568b0453cb3e6a69b5853cb3e055b53453c3c20558b0499a3c26a10f081560756969f6432a04b0250f087840ab374ac8053cb1d1e10ed44fc07103f34b15fc6e91d486547844cd14913345824cd,0xacf899a80c] (by decide +kernel) hn hp trivial
def s196 : State := ⟨[257,223,220,246,169,204,203,190,165,229,248,261,278],0x880000402322013898c0d448fb223fbec9f6bfffce4ffca7f5379b218760ba10d5c8c86860141622201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p196 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s196.OK f) :=
  refuteChunk s196 [] [0x10bb81d474681436bb50963ac31038a8510286bb14f93e497029f509a84c0e6d3537e9bf62c20931c3814009a4ef6a12ccd0582be599b4d4570b336a13499426d4d5932404b54090160b0f49f229f4061aeda84b282f70a7d1dc07102b81d9ea65e837e82b566c4f5,0x1699459035504e72620b0e083c259b348c71280a2d501c84dc0914051344da2d4d2d52ccda583926a689a09c009113709a1a844d114ca4700e07ec160a0307060732e501c12384f96a68b056664a56a693e4582299056b8800ea3903f638800e26e11d2459476a2c1,0x125fa0509c0084270240410881c382062a2c807258d24700fc07d61eac3e2ca07260801c9838b0f509975091e07d2ea0211a8448f0392d015f2e4b48e1bb098e7041489b7899c17903e974dc5e07d03b4138752b2a71f38f12387c88b0aca9c7ce3c2ea35090582ac,0x4bb891c4618a7ce084ea59b0eb40d00aa592acd44f20aa03881ac3602b840a0eb4fd291c0c101a1a843ad035a8394283ad1d4c59075a17f0bd86c166c3870bdc139e84d2d48e38f566c0aa41616f01081922700f09028901] (by decide +kernel) hn hp trivial
def s197 : State := ⟨[95,227,220,246,169,204,203,190,165,229,248,261,278],0x20000000080000022088000048a302011a88c2d440b3203dbbc0cebfffd68dfd64f7153f208742ba10d5c0c0e0e0141420201010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p197 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s197.OK f) :=
  refuteChunk s197 [] [0x124c0a6cd6904e36686543269f548e16c4b6207c60ea0302f6f40593064cda905148085e9a3e06c0321ef897e17713ec1460bcb40264b4fcd687be5a0391dc7226579bb5191aab408272cd9a964ef37b20049dee477240f25238c3f14db50d0024ef1609bf478471d,0x10c434b097a08648e247072c4ac8288a6c7724c972520b0f704e01e48a6d656c3d1dc93bd882d4c03a81f5a964b80432471666d461d88a6d66c91c2701ad187807c03cb04587e8fa03e2cd966c8cd48e2cd51f428726389f9882901400acd58223b161e8e9473e193,0x1599a0316562b225a82100f64bf0d92cd436080c5958ae015a91c4fd022499091c27ca0305644f9160a47015a0ac38217a1a402c114da4b5014b2a049a004dac2c1496b51d0588143740ae10585ee2ee34d80c87b850930c1c5c2a240634b16663b96962ccc5366cc,0x160f024c0e2f4259b24707628013e512b167c7c22501b447148d159b2cac0d63a940082b41582be0b201c40d880159f23e85820ad05597a10020aa50713e4e108011e106a811c91c15624901542c10551398dfa4f926b82100f8d2c7ac8654d9890135d821183ae3c,0x10be2cac3044b01dc9a9c0e837f71cb51981a6d125d01d45442934f81b4452617c59f1160fb4b2a69685f032ad131208dcc6e604d72638e6096d3e1dca8512381b23ed12990022930d913249f2b3e1d8a8500e206c59f3469002b3337481cc532a0037481b1a3829b,0x105527e8974182] (by decide +kernel) hn hp trivial
def s198 : State := ⟨[222,251,220,246,169,204,203,190,165,229,248,261,278],0x880000402300037888c1565cb305bfd8c1c6bfffcfaffde4f7359b20c7689a10d7c0d070601494a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p198 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s198.OK f) :=
  refuteChunk s198 [] [0x1406024c54406869434b51c64b803934f987a6f651da025a7e8143841c10e107041e10628dc85ac3f51b9051c6fa40881f02f8814253865409af425953d4cfb43c269381d8d900ad45d01d1212d46056024c0e8d0d47182b0784a143f913115e880a693a044bb84f9,0x13618e41ea6d1f03b2051a6a2a24ed02a8784b1d4ed0f0960e8141502c752123b903f349923890a0be2405a8c9ff15612940f2a3b1dc8a4c2f905761e9ba5a7cd3548e0f0811c2b81510ee432aaf914905ec0e8093509b4d4b8417f6862c95426c3d26b86c166ab30,0x138417b9038c415099bb18820ad151285142682c69aa8508fa14b69ab49968080c51d8f0876a0732e502a95bc3b90be1c2160a6b134f0ee05442ac1dc01f8364074056b4d4db70517178a4e0ae6e90be351da5af5303f34d4b5636f1ab85f1ea61950c98a4c2a217c,0x171e865432681c4023490dd23c28288a4c9080aa0d5347c0ec8142672071028b1d61296793b40aa1e12851004c3140a0a8078428e4848ee5a5a5ee0caa07100826257201284b225605686a9a6ab2a40a13100fc07d6934178b7cb260c517100e63aa15116f91d482c,0x12670a8963ac0d14f89a05321b026706c80f2b0503a02b4e10e2b0550ef91ee0aa2e5022da6a07660f38bc76a36f61e81d9a7c0aa69a92f45440ad25c3d4c2f8d421dca0118626c240212f5a8c07e0bc024c3606a30a5b0c56544c440a0a59a7c4c41e106c187a2a2,0xa0701267044048b04998091416129c9262b237ea045476d262e50ee05588140d901d102807b40e349987a5ee0550ed40e60aa] (by decide +kernel) hn hp trivial
def s199 : State := ⟨[217,251,220,246,169,204,203,190,165,229,248,261,278],0x8800004023000b3888c1564cb324bfbac1c6bfffcf8dfda4a7b59b208f789a10d7c2c260601494a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p199 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s199.OK f) :=
  refuteChunk s199 [] [0x12f4121da8281436b8a6098e4ef16086a877c6cf055349da4eb2b243a7ac15ac11277acac4caaff049a0b09986ec263824c0ea6d6039c139c98e3e60893bd656e4c57fa40c9a2b2b40602a83604cc69f8b109ca90340a06c01541565982ba582282c1e1352cdfa811,0x10c50ed89c01920388a7c15a4d747d060963a5aa1492bfd87a4ef15134d853670850b82ac9de38f14909b91a20ab03f0a8965609337d0649a4c3be40e24709c0192268b49894026502e240d3d66e414f81d00e2c3d47d2071018d2626b9be8588c29049a0509a29f5,0x1275352c9308ef5959c209d4d1f16220b0dfa5e82779c201544ef160931c1184c914fa4309ae4b0264929853e3c204734a0e10b331df13249a2b2b37d30fc9de6f62f413bc99a2c10568b04e1080441602b45441b040e0ea05441b0056acac1264e00c9240c9ae3c2,0x24ea26b82445708e30d0126097ec3d7a44179a7e3c226213a903880c6930b11a7e6cd2498b110283be15c0a8c7844ea162024540039915634fc7846ec] (by decide +kernel) hn hp trivial
def s200 : State := ⟨[207,95,259,220,246,169,204,203,190,165,229,248,261,278],0x200000000880000220880000482322011988ced446b3203dd8d2cebfffcf8dfc26a5173f21c74aba11ddcac060601414a0a01010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p200 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s200.OK f) :=
  refuteChunk s200 [] [0x11e106a81580aa049b4d5a36d3538e8f09a6a3c21e10f081580aa03b0f0832a3ad0550ae167c71d38b0f08e104d11510eb5442b4038e9c209a22a21d6a885a6ad28160b4d4784b0a3740b049882c11da82a9a6a82c1e10eb455829638eb4d5a502c10d82071028d46,0x105682ac77471d3840b049a40aa0560ae0e100ab26902a81582b80d90f080ec4ce27c8b045446fd0498ee876a4c41608a641260705998ee41263b25850a889921820cc86541541990ca8ee815a1990ca9b58d903b638e82b5a6ad281608f083540ac055024ce3a0ac,0x103d8b049f22ac0ca82a85703c240e024499c07b4818ab10281b027c82b41582be15634d49a23c238405f072038c1da8a8076c2c127c93e458207215f0a8c7744c926202ac1543ba1dd1bf41263b537d066432a0aa0cc86547740ad15c0e4967c71d3840ed8774b3e,0x10cc86541541990ca8f0815a2b81d501d8126b3e38e8ab078471d0ca82447724ef26902ac784b3e37201d099c0aa1d686641586fa] (by decide +kernel) hn hp trivial
def s201 : State := ⟨[95,259,220,246,169,204,203,190,165,229,248,261,278],0x200000000880000220880000482322011988ced446b3203dd8d2cebfffce8dfc24a5153f208740ba10d5c2c060601414a0a01010000002200001⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p201 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s201.OK f) :=
  refuteChunk s201 [s200] [0x138402b0154b2b40a2430ba60ad59593bc99282c599a05141cb2b4162044e48b2b48613a815ab2b404b5196668012778f08e486fa26620441544d13842cacde65e827502b50220aa277b0fc9de6f21e12cade9eb1516093440fa2c159597a09de8113921bf6710518,0x16a381c8754a3b056b4d478482c1da824d2485ca0551c205640ad38e8f0815ad3537d02b58662ac1dab52c50e19969ab4fc332d3e0ca8ee452692448e2428b843c21590ab1248b331340590784d3a0b10f0815a7da49213105821aa0499b5947681140a13e52360ac,0x1416240c5648144161bf52122c10458ed9ea04ba055a430582a3b4088ed412692438402a92482b838402b4e3a3c2056b0f495c80469a9be815ac3340e2010d9a07e6a58e28e103ad69f34d475a1761e1065436071d1510ee5a5806224f82ad87a2962672491476708,0x127d1c911a217f1e12ca9a5ab2b39213bc7841aa392204415a6cc049ac4165625c1c2013470829f14cb51d428b2b277a044e484fa] (by decide +kernel) hn hp ⟨p200 hn hp,trivial⟩
def s202 : State := ⟨[259,220,246,169,204,203,190,165,229,248,261,278],0x880000402320011988cc5446b3003dd8d2cebfffce8dfc24a5153b208740ba10d5c2c060601414a0a01010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p202 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s202.OK f) :=
  refuteChunk s202 [s201] [0x1277a044e486fd38423cc32a3b5696865458271d59f20290185ee3841344bdc70838e81c8fe44d13790ab0e3a0ab277b4d5a504d138413310384c972593bc77271d384131da6ad28595b09c76a0ad3841c7567c70816081f80e629905682ace101b21e11462710d4d,0x13921fe415a7da2670135a8405203b0a7c5327da14c93bd656809392351c9f482c2778a1477c2ac38ea860324086595bd51656b2540882b52186d359593bc582b2b056b5190124c75958f08e486fa266204415481459582b50220aa277b0fc9de814268bd016565e8,0x12570240e2c91c4161bf4bac194056924cfb48112622044df42a20c506480f6079277935cdec6f205697089f4d3a0c91c91248d4b48e204415a5d648d93e567c0aa0568b045704d203b2cf8e3a6b238b2490a303c269993e8e48e3e038aca9248d2d5959c916564ef,0x137e93485701903758f085343b60c52490104e4c38e8ee41260ab0550f09014b3e2d51690304e4c0ca1460e482b82e54179022a1448e2044e2cb3e04614600942733e8a044b54a140b22070324d2014f9bf45705ca3920ea9c7c2b82eb247103818a15634c4dfad46,0x12d513e8784e4c40e1bf432829840482185820724089bf5038c3337481f9a964ce4920229038a141e10651038a140c11c7415a3c204524712147f2160a8ecbb87243740628e104930c12851c985dc49213e40f62c114c021858207e59593489de0861e10650582724,0x2e4e15f0628b7081c2cf16a8e4859e] (by decide +kernel) hn hp ⟨p201 hn hp,trivial⟩
def s203 : State := ⟨[251,220,246,169,204,203,190,165,229,248,261,278],0x880000402300033888c1564cb3043f98c1c6bfffcf8dfda4a5351b2087689a10d7c0c060601494a0201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p203 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s203.OK f) :=
  refuteChunk s203 [s199,s198] [0x1156023da3217c15106541167085932071476b2b51d8a8c112903408a0b16567da3842051a8ea143842c41038a3b40a1aed656c3d03f01f89700766a5a0b1428d473840a7c53270816216ec72080a02b351d0225aa03b1bf502229f04981350284ef27ace26710518,0x10d80ee47841b0264a0447843b9404aca90582a25931bcd0585dc0d82cad0288142779c10784d422df02409d44ea0c902407847040c50f089d419438213a9e8282c3840f091f081c38213587847e90c1346410c0843841380328d191e492602f46de1d5174c11e4a9,0x141601d92127f2028a050de42b80b701c094e7da58e9be876a18d04502b5c8c08c1d2352ce1017b4060ae00ec82c5959b30d8c82c15c1be831a4f937909b89a2d1b5099bc84f409314fb105e9e4e004982b4de4d355999b909de0ad59981d5426d41595a0449ea3c2,0x1408a4049d43c90480f089c0811480a0b09d43c925f82103244bf03da070120b3559aa004de6b3559aa00494e7082ea284da84f5036bad00992d3603d3d407923b948e30940968d571e38896545d46a120b0558d324163d3d0588113820f096563b568f85ec122814,0x22914861c20bb85d668901342f6074404b4d49ac8da48e1c205702b240a0f096666c11bfa4711c6b1f12b23440fa07461282a83603b959286000f46c327c9b1897407a03a86c053e4c91e113bcd860aa408a0b10283b50d51c107843840ae1be89c008c] (by decide +kernel) hn hp ⟨p199 hn hp,p198 hn hp,trivial⟩
def s204 : State := ⟨[227,220,246,169,204,203,190,165,229,248,261,278],0x880000402300011a88c05440b3203dbbc0cebfffd68dfd64f7153b2087429a10d5c0c0e0e0141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p204 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s204.OK f) :=
  refuteChunk s204 [s197] [0x14061261a8627b45d9f2493cb353e496ed01849825eb52d0382b8047b0fd87e81c4061aed038c4159a939497007d35d8f0897007c35d8ec90388143f8a46c92607125e9279058e4c27001c87924e52e50f0923648e03b064c97a82c7260f0a09cb3638e9c12710d4d,0x114db48124807215c0a34dac7f1250205058219425e8f08e3a7f9693acd96564ef1dd349c1561b240506a8bd06f303e0a443266d703e8a6c79282c49213bd0384a32e68f249c02be05513a83643c282a1f68dac4ce1608f09a8e8141e10ae166a7c961f9f2493c5c7,0x138e8f08e10d4603f2cad608d1c35b92f56560861e12cac9ded293fcb49d67c0ab1dc93bcf92c416a32cac78471d384234409ac1e039349cff2b3e59013bc9a4b3e3fc8a28b687c805586c85827f959f06a8bd0708277b92897a1951e11fe49de0aa3f60ae0b68b12,0x115902b09f24d73fc935c15870438e86c810ce3c0d9207036080c59582b45706bb59b0a890185e803cacacd980862732ccc7526cc599b4e4d9829b25c06305702ac41624247520ad69b1c7415a29f6a3acf8126c191dc932566cb3e14d86c9c947c9056ac80364d36,0x1160acf941c3c2693acf81564ef27c82a9a4e7f926b0b0499a0911e135041564ef14c0b0541c4f93fc9c201585e8] (by decide +kernel) hn hp ⟨p197 hn hp,trivial⟩
def s205 : State := ⟨[251,260,222,246,169,204,203,190,165,229,248,261,278],0x880000402b80027c88f1565dbb01bff8c9e4bfffcf9dfde5fa059b20c7689e10d7c19030601494e0601010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p205 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s205.OK f) :=
  refuteChunk s205 [] [0x10552471214d261cb06c0dfc5c4584813408a07461ea824d7c08b15124711f03b937f2c9897a81437f0a442fe07751d855c52407737f1ba4784d190c40238bc43b90ca8ea12382920d8346587a9ff5a006c0544b402669bd9c9c90a1e120b0bdc4b3048a0249f20cd,0x15a00f24e105ee4939bf5022d132700f2495009148e135d03880c6930b110226fd51da84c51029103ba8ed23890a05512cda1aa14374ac1d2145b61e10ab1eb2d2626906280fc5e226234d14762ac37f01d1214d262eb20b0bac6fe0550a890048f314f97890589f5,0x28114851f3891c16871612783445c44088245c940aa48e1c2058892738413a8e104ea0b2058076c2a2048b505a96074493a025a7e07b03b139524ed416992bd0544d3f151249c15a81148e1330328a1268c9c212028016149c049d46e4400b0a4e024ea] (by decide +kernel) hn hp trivial
def s206 : State := ⟨[207,265,222,246,169,204,203,190,165,229,248,261,278],0x8800006223201058c8c85470bb34bc78d2debfffcf1ffc67fb179b21c742bab1ddc8983060141422221010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p206 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s206.OK f) :=
  refuteChunk s206 [] [0x116086649a40aa59f0ef967c3aa0cc86545824d20569b5812617c2671348d8607e1c20b040cad126968ed567c3be69a9331a6a4ba59f34d4dfa3c226634d4784d350c11ac497e0ac0d90ab1248d4d5998f08e0870438217b8b62b333f917b87320ad160a46c9f2415,0x11cb02b433207e15624909f2d4d1560f0857092404316f167c80a726022da8ed4769c97341169246999b889885d36a3202899c18d3809331c9607b82b8ed4e0ad3536682b497a4ce3841331a6aafa3513d4015a0930d5351c99cb3e1d5066432a2c126902b49a44ce,0x4e083c21608ab1a72c330ca8218bc43c23840ab09f27051e10a7c97ec331d8b52ce102ac69c9ba432a7086a11ba47843b125eb51832a3b11562491a84b1d613b4e47623c205692c07841aa1608ab1248d392e98b049881990ca8b04158195] (by decide +kernel) hn hp trivial
def s207 : State := ⟨[260,222,246,169,204,203,190,165,229,248,261,278],0x880000402b80005c88f05455bb00bd78c8e4bfffc61dfc65f8059b20c7409e10d5c1903060141460601010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p207 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s207.OK f) :=
  refuteChunk s207 [s205] [0x10471c10968b261621c1099a5be1620699236d4d3748ed499c1b248e12d1a985e248d93a90282b82e3b4ccdd2b2a40206545580910bb81ac0fc80c25c249c53e6e82cc23580fa06b6a62070b6cd3340e35341223b540a01f8784a0838206510388142f713e419a415,0x137234c8792d321e49c1450cd4d518b46475a195374a031a4c5c43748a7cdde5e22693499a4c3c20d8177075029f377935da583c959f2ccc52c6ca82b82449ae3c203f0f0453e195048b46501882c2f724289f22c46a613a8dfa4d20ca16f07921a00ca16f89a44a8,0x138417b8e104f9066b535a266fd05502440e490a513a0703501a204234980e229f14b02a832408450934b4dfa4cc3720ab03646e948517590583c259292e16207f21cb06c0dd281458d0624dde3b52d881c8dde912159135da9aa131e48eb587a28025a92d567c8fc,0x10488ee433209103da46c5584f9066b5367107f905582449ac7162f713e4e100cd68501cc0e25be055247102882c48e024415a0ab46681ac0e43b441602a92387082f70ac81540912f724281546fd27c9c205580ad38b06c01564d61e101c472c80c3748ee45704bd,0x14022004e021b22751bf49984f96a58f0811cd4b15613812384b451d9bf5a965e2614a0110388112f113e49aed4b0d92428e1081137d0518b5815a2db0ac8f902b21560a749d48141dc8ab0e109eb1dc862c784b1d1dc8ab05404bd056823c55829d0caa37c53a81c,0xa0305584ea408971c32a0821dca0b05580914938218bc43c238417b80fc07b3840ab09f20cd263b52c9aed32361b49c5448092ea13a903880c40e16f10225e2] (by decide +kernel) hn hp ⟨p205 hn hp,trivial⟩
def s208 : State := ⟨[265,222,246,169,204,203,190,165,229,248,261,278],0x8800006223001058c8c05470bb14bc78d2d4bfffce1ffc65fa059b20c7409ab0d5c0983060141422221010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p208 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s208.OK f) :=
  refuteChunk s208 [s206] [0x1048a46c588d4c0bd85dda4207114c824da8e69c14902b0dac3a948da0509f22ac486246dc7c3c90488ed81544d21621ba40f470426938f879281469686810281aa03b0ea4ba6d4d72602291b46b11d482289a41aa03f0ed8dfad4d6a60b112364f951890467100cd,0x14089c20dace4c0452470dfa8113748ed499c3c215c1c209f22920c302b076cd2725582a80d60701da9b880e66b114f8a651806e90d512e8154d47693a471a4e4f9408a051a9a70115913e4dfa4f9408a8ecdd24b51da93110280aa6a6a4709281940489710928194,0x13721c149f2411725b5354763c914f8688998d2d408b4b41262c468f8ed87920aa693344c3264cc048a044dfa81127ca470f9c70427ca024e107040420ac85584f98b11b59a520ac1db2470762d2969386c01544ce404a051a9ad4c04213e4dfad4d27ca0454766f6,0x115c1bf547681136b416c4f417535b34b412281c1d09be897e2c43e705d51de2c437e93814768112089b5c0e6b2535896c50581a80aba0300eed341dac1445323a13f093e5c968f72f12ccc53e2932f1349c76a8f71d4a0049f24113721c1474a4ba15c1b58122811,0x105692fcfa23c20498ed9028a3b40e20501147081561fc9e84b3e1de06a81563a50d4352c7620911d8acf8974d351daa8ede84708056b535238708481a3340fc3ad37b240c31305e6998ac811291c156242875a1a84060eb4dd20916a6822c57008a4851c211de708,0x2d1c03f2c94354086505062876c0ad82f0e0cdac5a703996945241aa] (by decide +kernel) hn hp ⟨p206 hn hp,trivial⟩
def s209 : State := ⟨[195,222,246,169,204,203,190,165,229,248,261,278],0x880000422300005888c05472b300bc58c0c6bfffd63dfc65f00fdb21c7409bd0d7c0913060141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p209 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s209.OK f) :=
  refuteChunk s209 [] [0x12de13bc3402c472601d9a8e4ef0d00ed49de2c427786c0360e4c0461751a6a6c31608618e08f5926912f88227f22e51ba452c4c46a3921d65481c04301f8dd24b869c863482a3b96998f0815a4c81609bf832a4c81e1024c0f2d4b1608ee415807716220289f20cd,0x12750ae01586e81dc82a80fce4c48e06c05321aa05602a89de0aa4089349028d4d26220301080aa59aa0309f2a3148502a87822b84852cd501818e15c247035c2c14852cd50186ca2e20680588d210359b581264bf6a6b9310284f948d8b109cab3538202a9c9880c,0x1485349878470505513e547670427ca04562829126212593f44f904213a85640ac3821b0c0fc1aa0562024154d4203f2024e080aa7261349028d4d492247011c08a03b8ae123808e04501d8570e4c59801dc57008e15c064011c2b80c53931a664d237e81d94761b2,0x16a3021923890a277a02503881425f8b109d481137e9330324d3351db4989aea3b04234983641b026b8a8901818251d81f9a6691c] (by decide +kernel) hn hp trivial
def s210 : State := ⟨[217,228,246,169,204,203,190,165,229,248,261,278],0x880000402300081988c05640fb80bc3fc0f4bfffcfddff64aab51f208f519a10d5c2826060141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p210 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s210.OK f) :=
  refuteChunk s210 [] [0x12750b10dfa82c03b0a8853e81103f2050fc22c416245849980aa40893a8e10a124160f090023c21db16f98524ea406200583a7012750b10dfab2b1df0a643540ab3841bd87203c214c9c201562c12778ab015607d1609bf45824a54fab0fd02281437e824ca36415,0x10498f085824ef16086507840935998ee9a9a72428d865103880a48613a899819440e17b87844c44861bf477481137093bc3645e803f01e497e91c40e20445584c91df307878481c37e8b1164005148e20b072c0ad252a04501482c032a0049d4802406200583a701,0x12f713a8dfa3b903f0ef81564cc3921c7502207d0499bd8544093367a0318524cd1e4a8605828011499c74156c3537e93bca36d4d1dc86500fcb0461fa030dec09359f0a783288042e101dd87e80c37b024da9a8115998b049981941608f087742be37eaccc5824ef,0x1375b4fc364b366149c907843b62dc20318527012f713a8dfa8115821bbc784c3f40630a499a3c916081f43282c11e10ee8e4851b40e0af96146ef26ba0447841942f71bf478480a03e93bc78490c3922cad0380911e12071a828116149c907843b62df2031852701,0x28113779bbc5821b259b0f08dfa6fd4050b051f46fd37ea0285823c21dd1c916561b24012448784090] (by decide +kernel) hn hp trivial
def s211 : State := ⟨[228,246,169,204,203,190,165,229,248,261,278],0x880000402300001988c05440fb80341dc0f4bfffcf5dff24a8051f2087419a10d5c0806060141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p211 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s211.OK f) :=
  refuteChunk s211 [s210] [0x16a302456664bd1db0ee81562c14860ee81562c428dacf8fe42ac28db078e0851b1e1246da6a093481b07967c4c41d6b4d5014705594133878491b595a424a365ee1e102b45886f23820ab14628142dc1c1099c7042670ef8a3a0915958f252182c428990567100d0,0x13840ab01227082701c10784a133721bf8a3690315f146c9d681125facac57ca3b4089324e100911561c10dd83c9481a004dd638c0ca01f5a6a4e00488af8a3a51315613250384e03822cd878451b2f702b4a364eb59f0ef8e083be1d28e8455890359f02ac126d42,0x10550b1015a81c0c92cf899c1aa14f8ed433281426706a0e083be59982a96664bd2672ccc76c0ad1622cd8a3a0cd59f2028dfa3c21e10ed49986e41df06a85584d10ca9c59e825d32623509a724d16a68ec458281404802ac126d353841bc8a3651d40e2004e0a2ac,0x10d9207077c3b661eab7da4c4cc4818ee83183be1db0b1015482c28d944c5640aa15c02b49d62b805682b45701ae37796f905851b1591398dfa1928b2946d666d3537e824c1222ac26716f8e082ac3820ef876cd355999b59038b3e2dc1339a843be0d50b0566c814,0x1160a0b0de43c228d824476a3b059f34d40fa1aa699307853c1941c816f87844c90d53929236b2b5941b4c9923c259581f4dc25ee1e102b4588d231e10e8410407e2df0f0877c1aa1c62c809924c90568b1125a8043760b107842c4056246cde44f959b1bf477c2c4,0x11e112d05403c2] (by decide +kernel) hn hp ⟨p210 hn hp,trivial⟩
def s212 : State := ⟨[222,246,169,204,203,190,165,229,248,261,278],0x880000402300005888c05450b300bc58c0c4bfffc61dfc64f0059b20c7409a10d5c0903060141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p212 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s212.OK f) :=
  refuteChunk s212 [s209,s207,s208] [0x105581dcdfc3b90550f0878409326734f858207e6a393380fa09314f2cc1248d337a3167924807e37f01f8dd24f92670f08e3a2c10d501f47846f603f1b581264ef1dcb5354281aa055351c78471d1e12ccce3a0ab37581cc126a141e102b49f2415066a05271051b,0x1055a0449883c205696f0968e282668f0987ec3f6189ac8d9e0ad1e106a8784d4b16082b52026fd4089bd897407e6a334b40e4d4d51d93e52384ef2640f0835c3c20d523bc5823c204986a8dfa81150a1ba47840ad1e11334dfc3b90ca93e47841aa049a8509a4b35,0x12750ab01040aa1e106503200ab48e16d87103be0ca138015a0ab4048f245447081c802449a42a2055970878480126212f47843be05686509a4d4d37106509d441525c0a8899a7081df12e03284ce06682ad2389fa36b104547691c2e10b0430c18203901bc15ad47,0xce2a71207e2750ef854490103f01e45440cd0668a889a43be0550334e081ae48d8ae077c0aa50906287700cd] (by decide +kernel) hn hp ⟨p209 hn hp,p207 hn hp,p208 hn hp,trivial⟩
def s213 : State := ⟨[231,169,204,203,190,165,229,248,261,278],0x8800004023000018a0c01402ba00351a8cc07aaf4c0fec27e0051ba08340ba10d5c0802868040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p213 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s213.OK f) :=
  refuteChunk s213 [s48,s46,s47,s38,s39,s43,s42,s45] [0x169dac7cfe27e16a0a46c570d3b2690f056807f13ecb50454629d2dd82a8dfa3b60d51bdd838c1c2cc09a0d5251303f2cac7844ea37b93a98505131e49c90dfa4ff38213e89d43c93740b0502809037e86a9a904ff27f8b04e480aa0684e327160d29c54e26710404,0x159f351cdee4e613f86a89cc3ba6a393d451e14d2d285d49062791bb9aa40fcb1405534b49ead2726682a8784c2803f2cac7742800ba92d1666a0958f93340be1b258f967c29237726682a80fc17559581ddeb24ea14f81f8778d415a013fc51e1730b6a8247924f5,0x10480f096809f502d0a88126f5503b824c1207d56a09b5c97e3c213c89cc94c09369f0241a404c925fa79da7ca271cf822cd983b959b35216662830b69c14d8a3b95958f09a8e09003bacada4008a595a84c9fe3b527a82a8dee1945098e7c364a3a0552cac784276,0x128db4e8122d2d28d8e841222c105602a9a9a51b1d68a8c3641b068e06103541b20d702b015472438213d419b38e9c68349a8207e36628c51f8b0a366344cbd03c25a013fc9eab351e139287846cc1df34f98522a25958ee4e0a6c51e1351cfaa179289865167c093,0x1055352cd7829603f2898120d0c1daacac5006f72dd81dc154d3a0568240d6018103e81dd660a26509ac289924ac056acd45825e837093d566a2b80562c814103ae160a898772a2716081f8dfcd3a28d8b047723b915c2d0057007751334e877209137f1b0c558b20,0x1509a718508a1c6989168520b2b382a42815a804160a84d2140ad5098a6d66cc3469d13956766e482e9bc9a9629f05682a96560777a99f4453eb3b51317a015a091055284d656ae10552c68120d473662cc16800aa5878ddd44eb402f417a05702ac05682416342ac,0x671e1e437793a8dde5c8048b51d850a273610a7dc542b8] (by decide +kernel) hn hp ⟨p48 hn hp,p46 hn hp,p47 hn hp,p38 hn hp,p39 hn hp,p43 hn hp,p42 hn hp,p45 hn hp,trivial⟩
def s214 : State := ⟨[233,169,204,203,190,165,229,248,261,278],0x880000402300001888c01422b2003418c0c0baadc60dac26a0151ba083409a10d5c0802262040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p214 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s214.OK f) :=
  refuteChunk s214 [s53,s52,s51,s80,s79,s81,s71,s72,s73,s78] [0x127797500fc3be371146d654d3603f146c77c3b93841ba455829f25f9ef897e29237492cc77c3b1056b53476c4ba1db06a876c0ac6a69c211e66c80d523cc0fc07b15612fc74c2b8056b534a104f917f1b903245081e10b10e10b4005513e4e2c4ea0694e2082a411,0x115c2388ba818659f3534e10708405146ca105dc04334b410c07e4050f0815a4f969481e58826e95a02030762a3a2f112f5a7c29b61f2ca89a43be59520096543be6a1aca81543b128d9c21a9a0ac3809c201586eb1df024c77c2ac14ea3f033209328d8244dd6508,0x11d8946ce10d4703f23f0fe4d2d0ca8e8853e4bf28d8ec478480c25f81f963b05b0bdb4b0928e4a4061ba4a363994062d00a363b11e12b84dd23c258a1b3105880c620b0d4dd229f25f8f085703b16a692f415ad2059f01f901504b47e0e84332b3e28d8f08e105ee,0x140a353523890a066a8ec15a4cd37b201073e2c10d513340f86cf03f28e8126d4d59828e80fc0931d192e07841aa048bcfda8cd4048e2404deca3b06693bca3681117dce3671938b9c54e2565407e03ca3f0e3af4659f34b4dd2195361a39873a18925f818c78407e,0x16a6b49c0fc90a38e9c201560cd27c8570126d2751da0b123890a38eac1472c29969aa851e8482c51da4712140ad6a68b0475cb350348609a343b003606a9a9a3c20499b58bac71d6a6a8eca104ef2700f0877c4cc1e10b0542618003492e0582724055b51d238f42,0x125d0ae00bc0aa69a974015471d03f02b493af510c402a815aa1c37d0a59ea290a699974015490a38e8f08e103c23f6018144c4c415c02289740608b10e4052cf426a30a7c9743c268992e94266bc0320e8c9742b851d2898b564ba1591ba4f66f4271ea4712140ad,0x33919c81030a364ff28d834419f38f9c71fe810881c] (by decide +kernel) hn hp ⟨p53 hn hp,p52 hn hp,p51 hn hp,p80 hn hp,p79 hn hp,p81 hn hp,p71 hn hp,p72 hn hp,p73 hn hp,p78 hn hp,trivial⟩
def s215 : State := ⟨[238,169,204,203,190,165,229,248,261,278],0x880000402300001880c09c00b250371884c0babfd43dec24e0051b2583409a50d5c0802070140420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p215 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s215.OK f) :=
  refuteChunk s215 [s113,s112,s103,s111,s110] [0x11de1c20154d2114906a899ad470451c21a8e1aa1e10ed98660896908a3c1584a00488225a8e39e14d1c20a1008a25f8ea500251b3f48245002708382024034018e04802298664c882f146ce105086a413e4a362c405614210287f92840becdfa0d2208ce267100cd,0x127f93d49de811408a49075207e46f93e45640ac37ea38d0182b237ea0449f26fd03bacd50022c10560ae0a360d251d8beda907f9382134876c19037ea3f07926f616202a923851b384170834081451d1ba476c29803f34e921451b38423dc31c0772f13518340814,0x1485146da8e186146146dc9408e2671f3878490a05516c42e28fc361b92da8e91c4089bf87722b8408946d02208a3842044dec0ac36b351cd863a614cb4853d01aa25f86a9a8e51b05602b0dac50828da0441224f9069309cdfa8112779bf49feb2015c3519c782fb,0x10c08a7c3209eb03e13a924e4be1dd2d0123890116234fc0c813403f01f1a7e3ba14c93a93d62a21df2cd89ae07e28423e8e2c4114089bf671938b9c51bd8a3a6fa048940d6561aa04813bcdfa4ff37b2cac5f64ff27ac178dd23a11e10228dd2ae937485cc9503b5,0x14819c91a903c269f86509d470826606500fc51b4809c220bcc3d40e1ee05441a814f9395c60901384146dc9c7ce0d10ed8f9c2a20d113300fa17924f0681038c412750beda9105b03f1fe9882b2b2751c2099819403f146d23870882f146d6803c2509146c5f6d41,0x135b12d495041126b86a0340d3f28d9c900f66fa6a40bec82281c380935c0f64bf16220503207242819420e2c2c40c80b1031c07e03234b54062c450181dce2c4bf17d90456564ea0c92bb00b87ce69f82a80fc29f28401eda904d70ca140c34007768e063894a07c,0x2179] (by decide +kernel) hn hp ⟨p113 hn hp,p112 hn hp,p103 hn hp,p111 hn hp,p110 hn hp,trivial⟩
def s216 : State := ⟨[242,169,204,203,190,165,229,248,261,278],0x880000402300001880cc1400f203341890c03bffc48dac64a0051b20d3409a14d5c0802061050420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p216 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s216.OK f) :=
  refuteChunk s216 [s189,s187,s163,s164,s162,s166,s188,s181,s179,s180,s190] [0x103f2470d905ee1e12bfc5321ae2f70b10bb8194066975819a7f90568ae019a0ab066a024bb8d416938f08784d274048b101581b00550b05a4e2c40563435012b3e38286c85880aa056b078dac90959a9c147728096938335474a269c64e2e71451b17dce26710411,0x105534ec3643be05534b1a424b40d90a3583c3be14982b42f8b3e0ca934835439a1dc8eb472c0aa1dc81f80f67052622025a4e0cd1e1350500272403f1c20bdcd4805628003280846a09bd9a4c3c2162350522a4c40d80244e10d410489c21a7291526b8f08bb829f,0x13f52cacdc81e40d31b216145e860e8f089de81137e834a71ed4d9c74e34bac0cd0be02b50020cd05583350125dc6a09b589748011e1349da3480968d2cc16500931c813347202c438e8f081581b03698f085820ac6939c745880ac686a02567c7050d9135c7842c4,0x103f024c9a42a20f202ac32880927781f815a4ef26382b49de80903f02b4e484c717d82ac9de4d228da3301224b31dc81f8a362fb0f22cad6561b20f2146c364724277b0fc9de7e415f13456560ad2ee0af83c83c22f10af83c8f4028dacac784c2960f1420bdc5b1,0x10f22cad0226d61db28ed4741aa25402296664eb51d9c75656f401608ee85820ad055a8ed6567242759bc90222fb28dce416663b626b8680bdc3ba05502b4a106f240886b967c5e86a32044360811595946c3c86c327789cd0123c23920f083c8c3f37f13bc3c84b4,0x19c94e44dec4ea595946d0084ea37b13d45f6d390488654a36a3b595a045640a3b048a0441580aa27a8335a742b20d502a9a8c6f2402022853c4f551d82b4dac3b5264824d16c7c91da8e85a364c94688ed499c3b03e48bec9eaa3b] (by decide +kernel) hn hp ⟨p189 hn hp,p187 hn hp,p163 hn hp,p164 hn hp,p162 hn hp,p166 hn hp,p188 hn hp,p181 hn hp,p179 hn hp,p180 hn hp,p190 hn hp,trivial⟩
def s217 : State := ⟨[246,169,204,203,190,165,229,248,261,278],0x880000402300001888c05440b3003418c0c4bfffc60dfc24a0051b2087409a10d5c0802060141420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p217 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s217.OK f) :=
  refuteChunk s217 [s195,s194,s193,s196,s204,s203,s202,s212,s211] [0x14160b1015aa317a10a7da8eb3650a351c53282c3762c4053e07614cb51cbd0814518a0b166cb2050423ccd84d4714ca3dc0eca146968a7d66c82c05696f85325e83f90b1053e1825950b04dfa29f5880b0415a07659b351d42881427793d67153899c4146082a1e8,0x159b20b144e6c203192f5a8e2995958ec1680b2b5958f24104b40513acace082995900a780fcc1c2de392810c6e90c213be0bc1781c8353566cb200d520509de7041e11bf587ea1471e240c58881450a0ee0588f540b00f241262c45901ac11a25aa496a07166c6e8,0x16998ef899cd3a59b20b01544ef273033419a0ac595a070588d4d416146ca3a50916202b419a4f5208ce3e71d38d9c64e2ce084c969d06c1c7c6d47250ed453c49e3820b10784b36055274053f04e72638f566c82c50706c102881c0c92029462b403e71bb1a3280c,0x12f435050121b228d9bd89f40cf40893a89ea4f5066946d0125d3277a024582a182e986c81544ea595935cdec51b28eb5350024c91df2cd903881c36b0ef89de51b38e9bd899a2b226481c831282c37b2cd877c81c69ca070a368010553534dec4ef0669ba01544ef,0x10d8207102229e3829f389deb3627781f0e48b36408946c9ae90c0d913440f890c03da0049de7051df2cd903872440e2044e4851b37b35340f61b259b146cdec4ef699acc053cc1d2598e8c126d4b40893bc9ae2c437b0ee56562c427520709ead4d275201077c1b2,0x19c81bac10ca1841620241121b22778664364b36277935d2181b235d81f121905e1df2cd903872440e2044e4851b37b13a80f81921df1c9187eb2050c146d86a29f] (by decide +kernel) hn hp ⟨p195 hn hp,p194 hn hp,p193 hn hp,p196 hn hp,p204 hn hp,p203 hn hp,p202 hn hp,p212 hn hp,p211 hn hp,trivial⟩
def s218 : State := ⟨[236,169,204,203,190,165,229,248,261,278],0x880000402300001881c01c80b244343892c03eafc55dac24a4051b3483409b10d5c0802060440420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p218 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s218.OK f) :=
  refuteChunk s218 [s99,s98,s100,s94,s95,s93,s97] [0x11592024558a3b38213387843be2f41044a3a2fb9c6946e71938b20a8bf8e3a1b22f40bf85fc41559b0ee56403c20560ae0120b30160b520314e4c20602b16600aa59802b0154d4d0481c147742c10562cec1542fb2da0ee45fc3c205613fc9f44049c54e267100d2,0x182f39289983c22671b8878480426b0f09c949240d3023d80c9241e11c207524d137f0b10158b201df0bec5580aa041066432a0aa045accc1166cd699a011a30493620a3e03323b12f41c20332d4d48e0ab123808f6a6a0105244ce03ea0305363a940094750124e0,0x1208947458851337923ccba808638406c8e106fe59b02a8da818c1d88ea4e08b2059b13443184bd59b1c10e10d1c36b93596401951d8b9296143b90d9203053629b0ca9bdcdc4d391daacd8e080aa37406c81544d620aa3f0b903c226b203076a2c40d90ed539807d,0x138213bc78441139213a857018a40a2c80bd051d1db06a812071d40893bcdfa4ff2778b10e3a411202034271c51d400869832870861f12f492619947786651f018c406098831880c400b0f4e1080116224707625c20d830c41548011e117a082208f032a8c52363be,0x140601dd01808620213440faa2149690549a25ee5900f081546fd27520456560aa28e9bf49d4a3b408947482a4ea37ea0445884d105510448084ff37e86290287081d90a4c784194277a010ba8b2b0d323f0dfa51327fb50525a708] (by decide +kernel) hn hp ⟨p99 hn hp,p98 hn hp,p100 hn hp,p94 hn hp,p95 hn hp,p93 hn hp,p97 hn hp,trivial⟩
def s219 : State := ⟨[230,169,204,203,190,165,229,248,261,278],0x8800004023000018c0c01400ba00345c83c03aad940fbc24a0055f208340da10d5c0803070040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p219 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s219.OK f) :=
  refuteChunk s219 [s19,s21,s22,s20] [0x128e94209fe1880560b11c9881427f839c8220aa4161bd8a1080c04313440f60775109c1587e6f606824b41ce82c2dd93a925a50820a834082a4ef04813bc7843be06813bd66c0e70560630fc8b2b16202b09fe4d12e3971c36407716203401580cf066ce26710d4d,0x11da9ba11c628d1d0a49cdd26e80d80ed458250817f063015a2c403e02a8b8e3ba37402a987c82c28494745fc0cd0691bd8a3a50327fac54120a3b40893fc1ce0e727f839c52c6e81e4a07077c4ea0ca13fc15441128e94209fe1880560af9c9881427f839d462814,0x151d82a9656a123e714208224ff27a8bec19e0ad05682447920aa59b13fc9d45ee27f9ba07926fd1df13bdc9429e049b9280ecd4627793fc15a82c27f93e49fe6e826ba0b053e09303901d9a8ed462f714249fe4ff27782b45f62c10d81ba0a10b36277a0b0532199,0x19c5ce288222fb1560639a8ce3c] (by decide +kernel) hn hp ⟨p19 hn hp,p21 hn hp,p22 hn hp,p20 hn hp,trivial⟩
def s220 : State := ⟨[169,204,203,190,165,229,248,261,278],0x880000402300001880c01400b200341880c03aad040dac24a0051b2083409a10d5c0802060040420201010000000000000⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem p220 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s220.OK f) :=
  refuteChunk s220 [s219,s213,s214,s218,s215,s150,s149,s148,s140,s137,s139,s138,s136,s147,s216,s217] [0x10cc86c8120809049824567c40c2841420582a26696a0243283c26999011a9a3be5180af94740ac5740f085821b251d1c914603be1e10b0568071d3f61298126a3a2ea01dc8084ef0d93500dfab36066ce4e7253919c8079271f38e9c6904671938b9c54e267100e6,0x115c0238dee5e80d71c594603be4010af815a80c4010ae03643c23921bf54742b20d113a8bdce4859981f40fa0ad0551a9c57c5d438097503640ad15f0f0857c802404b0fc364a3a37eb4cc0fc0931db352035440c382824567ca3a4048ac8dee1aa2841c747922b2,0x1275024501870804892e9a9a17c26912d43504ef37793bc808d4b264a024dd01903841bc84ec4ef05509d81260916a686981566f26a402ac0fc71d27792f8d866f2049aceda8c09351d06a815607e38e86a83083b236893bc78409337902acda24ef2020f25004194,0x672f3969cace505707082d29bd8dd61a8] (by decide +kernel) hn hp ⟨p219 hn hp,p213 hn hp,p214 hn hp,p218 hn hp,p215 hn hp,p150 hn hp,p149 hn hp,p148 hn hp,p140 hn hp,p137 hn hp,p139 hn hp,p138 hn hp,p136 hn hp,p147 hn hp,p216 hn hp,p217 hn hp,trivial⟩

def eightSeeds : List Nat := [261,248,229,165,190,203,204,169]

theorem eight_excluded (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    ¬ ∀ x ∈ eightSeeds, f x = true := by
  intro hh
  have allLt : ∀ x ∈ eightSeeds, x < 278 := by simp [eightSeeds]
  have h : ∀ x ∈ eightSeeds, extend f x = true := fun x hx => by
    simpa [extend,allLt x hx] using hh x hx
  have hn := noTriple_of_cnf hf
  have hs := assume_ok hn (initial_of_cnf hf) eightSeeds h
  have eqs : same (assumeRed eightSeeds) s220 = true := by decide +kernel
  exact p220 hn (edges_of_cnf hf) ((same_eq eqs) ▸ hs)

end GreenHitting

#print axioms GreenHitting.eight_excluded
