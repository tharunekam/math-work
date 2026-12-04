import Init

namespace W40PackedBoard

abbrev Lit := Nat × Bool
structure Board where
  width : Nat
  bits : Nat

def key (l : Lit) : Nat := 2*l.1 + if l.2 then 1 else 0
def neg (l : Lit) : Lit := (l.1, !l.2)
def col (a : Board) (l : Lit) := (a.bits >>> (a.width * key l)) &&& (2^a.width-1)
def put (a : Board) (l : Lit) (rows : Nat) : Board :=
  ⟨a.width, a.bits ||| ((rows &&& (2^a.width-1)) <<< (a.width * key l))⟩

theorem key_inj {l k : Lit} (h : key l = key k) : l = k := by
  rcases l with ⟨x,b⟩; rcases k with ⟨y,c⟩
  cases b <;> cases c <;> simp [key] at h ⊢ <;> omega

def Good (v : Nat → Bool) (row : Nat) (a : Board) : Prop :=
  ∀ l, (col a l).testBit row = true → v l.1 = l.2

theorem put_good {v : Nat → Bool} {row rows : Nat} {a : Board} {l : Lit}
    (hg : Good v row a) (hr : rows.testBit row = true → v l.1 = l.2) :
    Good v row (put a l rows) := by
  intro k hk
  simp only [col, put, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.testBit_or, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
  rcases hk with ⟨old | ⟨lo, hb, hi⟩, hrow⟩
  · apply hg k
    simp [col, Nat.testBit_shiftRight, old, hrow]
  · have upper : row + a.width * key k < a.width * key l + a.width := by omega
    have hEq : key l = key k := by
      apply Nat.le_antisymm
      · by_cases h : key k < key l
        · have hgap := Nat.mul_le_mul_left a.width h
          rw [Nat.mul_succ] at hgap
          omega
        · omega
      · by_cases h : key l < key k
        · have hgap := Nat.mul_le_mul_left a.width h
          rw [Nat.mul_succ] at hgap
          omega
        · omega
    have hsame := key_inj hEq
    subst k
    apply hr
    simpa [Nat.add_comm, Nat.add_left_comm] using hb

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

end W40PackedBoard

#print axioms W40PackedBoard.sweep_good
#print axioms W40PackedBoard.conflict_clear
