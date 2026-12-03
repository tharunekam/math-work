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
