import Mathlib

/-! Research helper: the Boolean-cube parity argument underlying the
low-degree diagonal subspace extension. Not a proof of Erdos161. -/
namespace W163.PolynomialDegree

def Cube : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

def parity : (n : Nat) → (Cube n → Bool) → Bool
  | 0, f => f ()
  | n + 1, f =>
      parity n (fun x => f (false, x)) ^^ parity n (fun x => f (true, x))

def monomial : (n : Nat) → Cube n → Cube n → Bool
  | 0, _, _ => true
  | n + 1, m, x => (!m.1 || x.1) && monomial n m.2 x.2

def omits : (n : Nat) → Cube n → Prop
  | 0, _ => False
  | n + 1, m => m.1 = false ∨ omits n m.2

theorem parity_false (n : Nat) : parity n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [parity, ih] <;> rfl

theorem parity_xor (n : Nat) (f g : Cube n → Bool) :
    parity n (fun x => f x ^^ g x) = (parity n f ^^ parity n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity, ih]
    generalize parity n (fun x => f (false, x)) = a
    generalize parity n (fun x => g (false, x)) = b
    generalize parity n (fun x => f (true, x)) = c
    generalize parity n (fun x => g (true, x)) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem parity_monomial (n : Nat) (mask : Cube n) (h : omits n mask) :
    parity n (monomial n mask) = false := by
  induction n with
  | zero => exact False.elim h
  | succ n ih =>
    change Bool × Cube n at mask
    rcases mask with ⟨b, m⟩
    cases b with
    | false =>
      change (parity n (monomial n m) ^^ parity n (monomial n m)) = false
      cases parity n (monomial n m) <;> rfl
    | true =>
      change true = false ∨ omits n m at h
      have hm := h.resolve_left (by decide)
      change (parity n (fun _ => false) ^^ parity n (monomial n m)) = false
      rw [parity_false, ih m hm] <;> rfl

def evalPoly (n : Nat) : List (Cube n) → Cube n → Bool
  | [], _ => false
  | m :: ms, x => monomial n m x ^^ evalPoly n ms x

theorem parity_poly (n : Nat) (ms : List (Cube n))
    (h : ∀ m ∈ ms, omits n m) : parity n (evalPoly n ms) = false := by
  induction ms with
  | nil => exact parity_false n
  | cons m ms ih =>
    have hm : omits n m := h m (by simp)
    have hs : ∀ u ∈ ms, omits n u := fun u hu => h u (by simp [hu])
    change parity n (fun x => monomial n m x ^^ evalPoly n ms x) = false
    rw [parity_xor, parity_monomial n m hm, ih hs] <;> rfl

def singleton : (n : Nat) → Cube n → Cube n → Bool
  | 0, _, _ => true
  | n + 1, a, x => (a.1 == x.1) && singleton n a.2 x.2

theorem parity_singleton (n : Nat) (a : Cube n) :
    parity n (singleton n a) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool × Cube n at a
    rcases a with ⟨b, m⟩
    cases b with
    | false =>
      change (parity n (singleton n m) ^^ parity n (fun _ => false)) = true
      rw [ih, parity_false] <;> rfl
    | true =>
      change (parity n (fun _ => false) ^^ parity n (singleton n m)) = true
      rw [ih, parity_false] <;> rfl

/-- A polynomial with no full-support monomial cannot be a singleton indicator. -/
theorem no_singleton (n : Nat) (ms : List (Cube n))
    (h : ∀ m ∈ ms, omits n m) (a : Cube n) :
    evalPoly n ms ≠ singleton n a := by
  intro he
  have hf := parity_poly n ms h
  rw [he, parity_singleton] at hf
  cases hf

#print axioms parity_poly
#print axioms parity_singleton
#print axioms no_singleton
end W163.PolynomialDegree
