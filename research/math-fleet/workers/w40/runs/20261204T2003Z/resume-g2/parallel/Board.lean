import Init

namespace W40Board

abbrev Lit := Nat × Bool
abbrev Board := Array Nat

def key (l : Lit) : Nat := 2*l.1 + if l.2 then 1 else 0
def neg (l : Lit) : Lit := (l.1, !l.2)
def col (a : Board) (l : Lit) := a[key l]?.getD 0
def put (a : Board) (l : Lit) (rows : Nat) : Board :=
  a.setIfInBounds (key l) (col a l ||| rows)

theorem key_inj {l k : Lit} (h : key l = key k) : l = k := by
  rcases l with ⟨x,b⟩; rcases k with ⟨y,c⟩
  cases b <;> cases c <;> simp [key] at h ⊢ <;> omega

def Good (v : Nat → Bool) (row : Nat) (a : Board) : Prop :=
  ∀ l, (col a l).testBit row = true → v l.1 = l.2

theorem put_good {v : Nat → Bool} {row rows : Nat} {a : Board} {l : Lit}
    (hg : Good v row a) (hr : rows.testBit row = true → v l.1 = l.2) :
    Good v row (put a l rows) := by
  intro k hk
  by_cases he : key l = key k
  · have he' := key_inj he
    subst k
    simp only [col, put, Array.getD_getElem?_setIfInBounds] at hk
    split at hk
    · rw [Nat.testBit_or] at hk
      exact (Bool.or_eq_true_iff.mp hk).elim (hg l) hr
    · simp at hk
  · exact hg k (by simpa [col, put, he] using hk)

def modelsClause (v : Nat → Bool) (c : List Lit) := ∃ l ∈ c, v l.1 = l.2

def intersectFalse (old : Board) (rowMask : Nat) : List Lit → Nat
  | [] => rowMask
  | l :: tail => col old (neg l) &&& intersectFalse old rowMask tail

theorem all_false {v : Nat → Bool} {r u : Nat} {a : Board} (hg : Good v r a)
    (cs : List Lit) (hb : (intersectFalse a u cs).testBit r = true) :
    ∀ l ∈ cs, v l.1 ≠ l.2 := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp only [intersectFalse, Nat.testBit_and, Bool.and_eq_true] at hb
    intro l hl
    rcases List.mem_cons.mp hl with h | h
    · subst l
      have hx := hg (neg x) hb.1
      rcases x with ⟨i,b⟩
      cases b <;> simp_all [neg]
    · exact ih hb.2 l h

def visit (snapshot : Board) (rowMask : Nat) : List Lit → List Lit → Board → Board
  | _, [], state => state
  | seen, x :: xs, state =>
    let mask := intersectFalse snapshot rowMask (seen ++ xs)
    visit snapshot rowMask (x :: seen) xs (put state x mask)

theorem visit_good {v : Nat → Bool} {r u : Nat} {snapshot : Board}
    (hg : Good v r snapshot) (seen xs : List Lit) (state : Board)
    (hs : Good v r state) (hc : modelsClause v (seen ++ xs)) :
    Good v r (visit snapshot u seen xs state) := by
  induction xs generalizing seen state with
  | nil => exact hs
  | cons x xs ih =>
    have someLit := hc
    obtain ⟨l, hl, hv⟩ := someLit
    have hm : l = x ∨ l ∈ seen ++ xs := by simpa [List.mem_append, or_left_comm, or_assoc] using hl
    apply ih (x :: seen)
    · apply put_good hs
      intro hb
      rcases hm with h | h
      · simpa [← h] using hv
      · exact False.elim (all_false hg _ hb l h hv)
    · refine ⟨l, ?_, hv⟩
      simpa [List.mem_append, or_left_comm, or_assoc] using hl

def sweep (cs : List (List Lit)) (u : Nat) (state : Board) : Board :=
  cs.foldl (fun a c => visit a u [] c a) state

theorem sweep_good {v : Nat → Bool} {r u : Nat} (cs : List (List Lit)) (a : Board)
    (hg : Good v r a) (hf : ∀ c ∈ cs, modelsClause v c) : Good v r (sweep cs u a) := by
  induction cs generalizing a with
  | nil => exact hg
  | cons c cs ih =>
    exact ih _ (visit_good (u := u) hg [] c a hg (hf c (by simp))) (fun d hd => hf d (by simp [hd]))

def conflict (a : Board) (i : Nat) := col a (i, false) &&& col a (i,true)

theorem conflict_clear {v : Nat → Bool} {r : Nat} {a : Board} (hg : Good v r a)
    (i : Nat) : (conflict a i).testBit r = false := by
  cases he : (conflict a i).testBit r with
  | false => rfl
  | true =>
    simp only [conflict, Nat.testBit_and, Bool.and_eq_true] at he
    have h0 := hg (i,false) he.1
    have h1 := hg (i,true) he.2
    simp_all

end W40Board

#print axioms W40Board.sweep_good
#print axioms W40Board.conflict_clear
