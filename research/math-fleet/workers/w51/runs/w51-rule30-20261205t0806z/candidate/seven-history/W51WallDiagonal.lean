import W51WallCascade

/-! An exact depth-independent equivalence test for the inverse Rule 30
transducer. The current bit and the disjunction of the two head bits
determine its one-tick response. The old current bit is necessarily
emitted to the next stage, after which arbitrary emissions can be
programmed. Repeating this operation along the causal diagonal gives
the complete equivalence class at any horizon at least the depth. -/
namespace W51.WallDiagonal

open W51.WallCascade

def phase (s : Pair) : Pair := (s.2,s.2 || s.1)

private theorem response : ∀ s t : Pair, phase s=phase t →
    s.2=t.2 ∧ ∀ b : Bool, advance s b=advance t b := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem preserve_difference : ∀ s t : Pair, phase s≠phase t →
    ∃ b : Bool, phase (advance s b)≠phase (advance t b) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem separating_word (h : Nat) (s t : Pair) (ne : phase s≠phase t) :
    ∃ xs : List Bool, xs.length=h ∧ headRun xs s≠headRun xs t := by
  induction h generalizing s t with
  | zero =>
    refine ⟨[],rfl,?_⟩
    intro same
    exact ne (congrArg phase same)
  | succ n ih =>
    obtain ⟨b,nb⟩ := preserve_difference s t ne
    obtain ⟨xs,len,diff⟩ := ih _ _ nb
    exact ⟨b::xs,congrArg (fun u : Nat => u+1) len,diff⟩

private theorem same_emission (xs : List Bool) (s t : Pair) (eq : phase s=phase t) :
    emit xs s=emit xs t := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    have facts := response s t eq
    simp only [emit,facts.1,facts.2 b]

private theorem program_size (s : Pair) (xs : List Bool) : (program s xs).length=xs.length+1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [program,List.length_cons,ih]

private theorem emission_size (xs : List Bool) (s : Pair) : (emit xs s).length=xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [emit,List.length_cons,ih]

def EqualAfter (h : Nat) (a b : List Pair) : Prop :=
  ∀ xs : List Bool, xs.length=h → run xs a=run xs b

/-- Remove one stage and one cell of waiting time. The remaining
states each advance on their own forced first emission. -/
theorem step (h : Nat) (s t : Pair) (a b : List Pair) :
    EqualAfter (h+1) (s::a) (t::b) ↔
      phase s=phase t ∧ EqualAfter h (dispatch a s.2) (dispatch b t.2) := by
  constructor
  · intro all
    have first : phase s=phase t := by
      by_cases eq : phase s=phase t
      · exact eq
      · exfalso
        obtain ⟨xs,len,ne⟩ := separating_word (h+1) s t eq
        have full := all xs len
        rw [peel,peel] at full
        exact ne (List.cons.inj full).1
    refine ⟨first,?_⟩
    intro zs len
    let inputs := program s zs
    have n : inputs.length=h+1 := (program_size s zs).trans (congrArg (fun x : Nat => x+1) len)
    have full := all inputs n
    rw [peel,peel] at full
    have e := (List.cons.inj full).2
    have outS : emit inputs s=s.2::zs := emitted s zs
    have outT : emit inputs t=t.2::zs := by
      rw [← same_emission inputs s t first,outS,(response s t first).1]
    rw [outS,outT] at e
    exact e
  · rintro ⟨first,rest⟩ xs len
    cases xs with
    | nil => simp at len
    | cons y ys =>
      have facts := response s t first
      have n : ys.length=h := by change ys.length+1=h+1 at len; omega
      have tails := rest (emit ys (advance s y)) ((emission_size ys _).trans n)
      rw [peel,peel]
      change headRun ys (advance s y)::run (emit ys (advance s y)) (dispatch a s.2)=
        headRun ys (advance t y)::run (emit ys (advance t y)) (dispatch b t.2)
      rw [← facts.2 y]
      exact congrArg (List.cons _) tails

def diagonal : Nat → List Pair → List Pair
  | 0,_ => []
  | _+1,[] => []
  | k+1,s::a => phase s::diagonal k (dispatch a s.2)

theorem diagonal_length (k : Nat) (xs : List Pair) (room : k≤xs.length) : (diagonal k xs).length=k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => simp at room
    | cons s xs =>
      change (diagonal k (dispatch xs s.2)).length+1=k+1
      apply congrArg (fun j : Nat => j+1)
      apply ih
      rw [dispatch_length]
      change k+1≤xs.length+1 at room
      omega

/-- At and after depth k, the exact finite-horizon comparison has
stabilized. It can be evaluated with only k forced updates. -/
theorem criterion (k h : Nat) (a b : List Pair) (ha : a.length=k) (hb : b.length=k)
    (room : k≤h) : EqualAfter h a b ↔ diagonal k a=diagonal k b := by
  induction k generalizing h a b with
  | zero =>
    cases a with
    | cons s a => simp at ha
    | nil =>
      cases b with
      | cons t b => simp at hb
      | nil => exact ⟨fun _ => rfl,fun _ xs _ => rfl⟩
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      cases a with
      | nil => simp at ha
      | cons s a =>
        cases b with
        | nil => simp at hb
        | cons t b =>
          have ar : (dispatch a s.2).length=k := by
            rw [dispatch_length]
            change a.length+1=k+1 at ha
            omega
          have br : (dispatch b t.2).length=k := by
            rw [dispatch_length]
            change b.length+1=k+1 at hb
            omega
          rw [step,ih h _ _ ar br (by omega)]
          constructor
          · rintro ⟨heads,tails⟩
            change phase s::diagonal k (dispatch a s.2)=phase t::diagonal k (dispatch b t.2)
            rw [heads,tails]
          · intro eq
            exact List.cons.inj eq

theorem wait_longer (h n : Nat) (a b : List Pair) (done : EqualAfter h a b) (later : h≤n) :
    EqualAfter n a b := by
  intro xs len
  have size : (xs.take h).length=h := by
    rw [List.length_take,len,Nat.min_eq_left later]
  have same := done (xs.take h) size
  have split := List.take_append_drop h xs
  calc
    run xs a=run (xs.drop h) (run (xs.take h) a) := by
      rw [← append_run,split]
    _ = run (xs.drop h) (run (xs.take h) b) := congrArg (run (xs.drop h)) same
    _ = run xs b := by rw [← append_run,split]

theorem finite_delay (k : Nat) (a b : List Pair) (ha : a.length=k) (hb : b.length=k) :
    (∃ h, EqualAfter h a b) ↔ diagonal k a=diagonal k b := by
  constructor
  · rintro ⟨h,done⟩
    exact (criterion k (k+h) a b ha hb (by omega)).mp
      (wait_longer h (k+h) a b done (by omega))
  · intro same
    exact ⟨k,(criterion k k a b ha hb (Nat.le_refl _)).mpr same⟩

def UniversalDelay (k : Nat) (word : List Bool) (h : Nat) : Prop :=
  ∀ a b : List Pair, a.length=k → b.length=k → EqualAfter h (run word a) (run word b)

/-- If any uniform waiting time works for a word, the depth itself
always works, independently of the number of prescribed inputs. -/
theorem horizon (k : Nat) (word : List Bool) :
    (∃ h, UniversalDelay k word h) ↔ UniversalDelay k word k := by
  constructor
  · rintro ⟨h,done⟩ a b ha hb
    have ar := (run_length word a).trans ha
    have br := (run_length word b).trans hb
    apply (criterion k k _ _ ar br (Nat.le_refl _)).mpr
    exact (finite_delay k _ _ ar br).mp ⟨h,done a b ha hb⟩
  · exact fun done => ⟨k,done⟩

#print axioms diagonal_length
#print axioms step
#print axioms criterion
#print axioms wait_longer
#print axioms finite_delay
#print axioms horizon
end W51.WallDiagonal
