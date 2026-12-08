prelude
import Init.Data.List.Basic
import Init.Omega

namespace Rule30WindowPacking

def pop (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => pop f n + (if f n then 1 else 0)

private theorem popEven (f : Nat → Bool) (k : Nat) :
    pop f (2*k) = pop (fun i => f (2*i)) k + pop (fun i => f (2*i+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega]
    simp only [pop, ih]
    omega

private theorem popSplit (f : Nat → Bool) (n : Nat) :
    pop f n = pop (fun i => f (2*i)) ((n+1)/2) + pop (fun i => f (2*i+1)) (n/2) := by
  let k := n/2
  by_cases he : n = 2*k
  · have hceil : (n+1)/2 = k := by dsimp [k] at *; omega
    rw [hceil]
    change pop f n = _ + pop (fun i => f (2*i+1)) k
    calc
      pop f n = pop f (2*k) := congrArg (pop f) he
      _ = _ := popEven f k
  · have hn : n = 2*k+1 := by dsimp [k] at *; omega
    have hceil : (n+1)/2 = k+1 := by dsimp [k] at *; omega
    rw [hceil]
    change pop f n = pop (fun i => f (2*i)) (k+1) + pop (fun i => f (2*i+1)) k
    rw [show pop f n = pop f (2*k+1) from congrArg (pop f) hn]
    simp only [pop, popEven f k]
    omega

private theorem popLe (f : Nat → Bool) (n : Nat) : pop f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [pop]
    split <;> omega

def envelope : List Bool → Nat → Nat
  | [], n => n
  | true :: rest, n => envelope rest ((n+1)/2)
  | false :: rest, n => envelope rest ((n+1)/2) + envelope rest (n/2)

theorem monotone (mask : List Bool) {a b : Nat} (h : a ≤ b) :
    envelope mask a ≤ envelope mask b := by
  induction mask generalizing a b with
  | nil => exact h
  | cons flag rest ih =>
    cases flag with
    | false => exact Nat.add_le_add (ih (by omega)) (ih (by omega))
    | true => exact ih (by omega)

-- At any forbidden valuation the two parity fibers cannot both be occupied.
-- Unrestricted higher bits are represented by the empty remaining mask.
def admissible : List Bool → Nat → (Nat → Bool) → Prop
  | [], _, _ => True
  | flag :: rest, n, f =>
    admissible rest ((n+1)/2) (fun i => f (2*i)) ∧
    admissible rest (n/2) (fun i => f (2*i+1)) ∧
    (flag = true → pop (fun i => f (2*i)) ((n+1)/2) = 0 ∨
      pop (fun i => f (2*i+1)) (n/2) = 0)

theorem optimal_upper (mask : List Bool) {n : Nat} {f : Nat → Bool}
    (h : admissible mask n f) : pop f n ≤ envelope mask n := by
  induction mask generalizing n f with
  | nil => exact popLe f n
  | cons flag rest ih =>
    obtain ⟨he, ho, hz⟩ := h
    have ev := ih he
    have od := ih ho
    rw [popSplit f n]
    cases flag with
    | false => exact Nat.add_le_add ev od
    | true =>
      have grow : envelope rest (n/2) ≤ envelope rest ((n+1)/2) := monotone rest (by omega)
      change _ ≤ envelope rest ((n+1)/2)
      rcases hz rfl with left | right <;> omega

def zeroDigits : List Bool → Nat → Bool
  | [], _ => true
  | flag :: rest, i =>
    if flag && decide (i % 2 = 1) then false else zeroDigits rest (i/2)

private theorem maskEven (flag : Bool) (rest : List Bool) (i : Nat) :
    zeroDigits (flag::rest) (2*i) = zeroDigits rest i := by
  have hm : (2*i)%2 = 0 := by omega
  have hd : (2*i)/2 = i := by omega
  cases flag <;> simp [zeroDigits, hm, hd]

private theorem maskOdd (flag : Bool) (rest : List Bool) (i : Nat) :
    zeroDigits (flag::rest) (2*i+1) = (if flag then false else zeroDigits rest i) := by
  have hm : (2*i+1)%2 = 1 := by omega
  have hd : (2*i+1)/2 = i := by omega
  cases flag <;> simp [zeroDigits, hm, hd]

private theorem popFalse (n : Nat) : pop (fun _ => false) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pop, ih]

private theorem popTrue (n : Nat) : pop (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pop, ih]

theorem exact_masked_count (mask : List Bool) (n : Nat) :
    pop (zeroDigits mask) n = envelope mask n := by
  induction mask generalizing n with
  | nil => exact popTrue n
  | cons flag rest ih =>
    rw [popSplit]
    cases flag <;> simp [maskEven, maskOdd, popFalse, ih, envelope]

theorem attaining_set (mask : List Bool) (n : Nat) : admissible mask n (zeroDigits mask) := by
  induction mask generalizing n with
  | nil => exact True.intro
  | cons flag rest ih =>
    cases flag with
    | false => simp [admissible, maskEven, maskOdd, ih]
    | true =>
      change admissible rest _ _ ∧ admissible rest _ _ ∧ _
      have allEmpty (m : List Bool) (v : Nat) : admissible m v (fun _ => false) := by
        induction m generalizing v with
        | nil => exact True.intro
        | cons d ds id => simp [admissible, id, popFalse]
      simp [maskEven, maskOdd, ih, allEmpty, popFalse]

#print axioms Rule30WindowPacking.monotone
#print axioms Rule30WindowPacking.optimal_upper
#print axioms Rule30WindowPacking.exact_masked_count
#print axioms Rule30WindowPacking.attaining_set

end Rule30WindowPacking
