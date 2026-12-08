import Init

namespace Rule30Control

abbrev Support := List Bool

/-- Supports are in decreasing order of variable index. -/
def legal : Support → Prop
  | [] => True
  | false :: _ => True
  | [true] => True
  | true :: true :: _ => False
  | true :: false :: xs => legal xs

def uniform (b : Bool) : Nat → Support
  | 0 => []
  | n+1 => b :: uniform b n

def alternating (b : Bool) : Nat → Support
  | 0 => []
  | n+1 => b :: alternating (!b) n

def join : Support → Support → Support
  | [], _ => []
  | xs, [] => xs
  | b :: xs, d :: ys => (b || d) :: join xs ys

/-- One elementary shear changes a monomial by its deleted pivot times
the lower monomial that was inserted. Products use unions of supports. -/
def changes : Support → Support → Prop
  | b :: xs, d :: ys =>
      (b = true ∧ d = false ∧ ∃ s : Support,
        s.length = xs.length ∧ legal s ∧ join xs s = ys) ∨
      (b = d ∧ changes xs ys)
  | _, _ => False

private theorem uniform_len (b : Bool) (n : Nat) : (uniform b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [uniform, List.length_cons, ih]

private theorem alternating_len (b : Bool) (n : Nat) : (alternating b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [alternating, List.length_cons, ih]

private theorem legal_zero : ∀ n, legal (uniform false n)
  | 0 => True.intro
  | _+1 => True.intro

theorem legal_alternating : ∀ (b : Bool) (n : Nat), legal (alternating b n)
  | _, 0 => True.intro
  | false, _+1 => True.intro
  | true, 1 => True.intro
  | true, n+2 => legal_alternating true n

private theorem join_zero : ∀ xs : Support, join xs (uniform false xs.length) = xs
  | [] => rfl
  | b :: xs => by
    change (b || false) :: join xs (uniform false xs.length) = b :: xs
    rw [join_zero xs]
    cases b <;> rfl

private theorem join_opposites : ∀ (b : Bool) (n : Nat),
    join (alternating b n) (alternating (!b) n) = uniform true n
  | _, 0 => rfl
  | b, n+1 => by
    change (b || (!b)) :: join (alternating (!b) n) (alternating (!(!b)) n) =
      true :: uniform true n
    rw [join_opposites (!b) n]
    cases b <;> rfl

theorem stable : ∀ xs ys : Support, changes xs ys → legal xs → legal ys
  | [], [], h, _ => False.elim h
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], _, _ => True.intro
  | _, false :: _, _, _ => True.intro
  | _, [true], _, _ => True.intro
  | false :: _, true :: _ :: _, h, _ => by simp [changes] at h
  | [true], true :: d :: ys, h, _ => by simp [changes] at h
  | true :: true :: _, true :: _ :: _, _, h => False.elim h
  | true :: false :: _, true :: true :: _, h, _ => by simp [changes] at h
  | true :: false :: xs, true :: false :: ys, h, hx => by
    have hc : changes xs ys := by simpa [changes] using h
    exact stable xs ys hc hx

theorem alternating_not_changed : ∀ (n : Nat) (xs : Support),
    legal xs → ¬changes xs (alternating true n)
  | 0, [], _ => by simp [alternating, changes]
  | 0, _ :: _, _ => by simp [alternating, changes]
  | 1, [], _ => by simp [alternating, changes]
  | 1, b :: xs, _ => by cases b <;> cases xs <;> simp [alternating, changes]
  | _+2, [], _ => by simp [alternating, changes]
  | _+2, false :: _, _ => by simp [alternating, changes]
  | _+2, [true], _ => by simp [alternating, changes]
  | _+2, true :: true :: _, h => False.elim h
  | n+2, true :: false :: xs, h => by
    simpa [alternating, changes] using alternating_not_changed n xs h

private theorem missing_pivot : ∀ ys : Support,
    ys ≠ uniform true ys.length → ∃ xs : Support, changes xs ys
  | [], h => False.elim (h rfl)
  | false :: ys, _ => by
    refine ⟨true :: ys, Or.inl ⟨rfl, rfl, uniform false ys.length, ?_, ?_, ?_⟩⟩
    · exact uniform_len false ys.length
    · exact legal_zero ys.length
    · exact join_zero ys
  | true :: ys, h => by
    have h' : ys ≠ uniform true ys.length := fun eq => h (congrArg (List.cons true) eq)
    obtain ⟨xs, hx⟩ := missing_pivot ys h'
    exact ⟨true :: xs, Or.inr ⟨rfl, hx⟩⟩

theorem all_others_changed : ∀ ys : Support,
    legal ys → ys ≠ alternating true ys.length → ∃ xs : Support, legal xs ∧ changes xs ys
  | [], _, h => False.elim (h rfl)
  | false :: ys, _, _ => by
    by_cases he : ys = uniform true ys.length
    · refine ⟨true :: alternating false ys.length, legal_alternating true (ys.length+1), ?_⟩
      refine Or.inl ⟨rfl, rfl, alternating true ys.length, ?_, legal_alternating true ys.length, ?_⟩
      · rw [alternating_len, alternating_len]
      · exact (join_opposites false ys.length).trans he.symm
    · obtain ⟨xs, hx⟩ := missing_pivot ys he
      exact ⟨false :: xs, True.intro, Or.inr ⟨rfl, hx⟩⟩
  | [true], _, h => False.elim (h rfl)
  | true :: true :: _, h, _ => False.elim h
  | true :: false :: ys, h, he => by
    have h' : ys ≠ alternating true ys.length := fun eq =>
      he (congrArg (fun z : Support => true :: false :: z) eq)
    obtain ⟨xs, hx, hc⟩ := all_others_changed ys h h'
    exact ⟨true :: false :: xs, hx, Or.inr ⟨rfl, Or.inr ⟨rfl, hc⟩⟩⟩

theorem unique_unproduced (ys : Support) (h : legal ys) :
    (¬∃ xs : Support, legal xs ∧ changes xs ys) ↔ ys = alternating true ys.length := by
  constructor
  · intro no
    by_cases eq : ys = alternating true ys.length
    · exact eq
    · exact False.elim (no (all_others_changed ys h eq))
  · intro eq ⟨xs, hx, hc⟩
    exact alternating_not_changed ys.length xs hx ((congrArg (changes xs) eq).mp hc)

#print axioms stable
#print axioms alternating_not_changed
#print axioms all_others_changed
#print axioms unique_unproduced

end Rule30Control
