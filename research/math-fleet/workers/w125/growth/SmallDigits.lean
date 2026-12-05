import Init

namespace A087597.SmallDigits

/-- Words are written from units to most significant digit. -/
def value : List Nat → Nat
  | [] => 0
  | a :: rest => a + 10 * value rest

def gap (a b : Nat) : Nat := (a-b) + (b-a)

def transform : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => gap a b + 10 * transform (b :: rest)

def constantWord : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a = b ∧ constantWord (b :: rest)

theorem transform_zero (digits : List Nat) :
    transform digits = 0 ↔ constantWord digits := by
  match digits with
  | [] => simp [transform, constantWord]
  | [_] => simp [transform, constantWord]
  | a :: b :: rest =>
    have h := transform_zero (b :: rest)
    change gap a b + 10 * transform (b :: rest) = 0 ↔
      a = b ∧ constantWord (b :: rest)
    rw [← h]
    constructor
    · intro hz
      have hg : gap a b = 0 := by omega
      have heq : a = b := by unfold gap at hg; omega
      exact ⟨heq, by omega⟩
    · rintro ⟨rfl, ht⟩
      simp [gap, ht]

/-- An output fits below a decimal threshold exactly when the remaining input digits agree. -/
theorem below_power (h : Nat) (digits : List Nat) (bounded : ∀ a ∈ digits, a < 10) :
    transform digits < 10^h ↔ constantWord (digits.drop h) := by
  induction h generalizing digits with
  | zero =>
    simpa only [Nat.pow_zero, List.drop_zero, Nat.lt_one_iff] using transform_zero digits
  | succ h ih =>
    cases digits with
    | nil => simp [transform, constantWord, Nat.pow_pos]
    | cons a digits =>
      cases digits with
      | nil => cases h <;> simp [transform, constantWord, Nat.pow_pos]
      | cons b rest =>
        have tail : ∀ t ∈ b :: rest, t < 10 := by
          intro t ht
          exact bounded t (List.mem_cons_of_mem _ ht)
        have ha := bounded a (by simp)
        have hb := tail b (by simp)
        have hg : gap a b < 10 := by dsimp [gap]; omega
        have ht := ih (b :: rest) tail
        rw [Nat.pow_succ]
        change gap a b + 10 * transform (b :: rest) < 10^h * 10 ↔
          constantWord ((b :: rest).drop h)
        rw [← ht]
        omega

/-- For a nonempty word with top digit b and length L, this is b·10^L. -/
def leadingPlace : List Nat → Nat
  | [] => 0
  | [a] => 10*a
  | _ :: b :: rest => 10 * leadingPlace (b :: rest)

/-- Decimal summation by parts in a form with no signed arithmetic. -/
theorem telescoping (a : Nat) (rest : List Nat) :
    9 * value (a :: rest) + a ≤ leadingPlace (a :: rest) + 10 * transform (a :: rest) ∧
    leadingPlace (a :: rest) ≤ 9 * value (a :: rest) + a + 10 * transform (a :: rest) := by
  induction rest generalizing a with
  | nil => simp only [value, leadingPlace, transform]; omega
  | cons b rest ih =>
    have hl := (ih b).1
    have hr := (ih b).2
    change 9 * (a + 10*value (b::rest)) + a ≤
          10*leadingPlace (b::rest) + 10*(gap a b + 10*transform (b::rest)) ∧
        10*leadingPlace (b::rest) ≤ 9*(a + 10*value (b::rest)) + a +
          10*(gap a b + 10*transform (b::rest))
    dsimp [gap]
    omega

#print axioms transform_zero
#print axioms below_power
#print axioms telescoping

end A087597.SmallDigits
