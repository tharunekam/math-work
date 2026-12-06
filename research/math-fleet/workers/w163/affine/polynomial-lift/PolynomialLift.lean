import Std

namespace W163.PolynomialLift

-- The following abstracts the restriction/derivative property of
-- multilinear Boolean degree. The algebraic-to-recursive bridge is
-- proved in the accompanying analytic note, not in this Lean file.
def weight : Nat → (List Bool → Bool) → Nat
  | 0, f => if f [] then 1 else 0
  | n+1, f => weight n (fun xs => f (false :: xs)) +
              weight n (fun xs => f (true :: xs))

def degreeBound : Nat → Nat → (List Bool → Bool) → Prop
  | 0, _, _ => True
  | n+1, 0, f =>
      degreeBound n 0 (fun xs => f (false :: xs)) ∧
      (∀ xs, xs.length = n → f (false :: xs) = f (true :: xs))
  | n+1, d+1, f =>
      degreeBound n (d+1) (fun xs => f (false :: xs)) ∧
      degreeBound n (d+1) (fun xs => f (true :: xs)) ∧
      degreeBound n d (fun xs => f (false :: xs) ^^ f (true :: xs))

theorem weightCongr (n : Nat) (f g : List Bool → Bool)
    (h : ∀ xs, xs.length = n → f xs = g xs) :
    weight n f = weight n g := by
  induction n generalizing f g with
  | zero => simp [weight, h [] rfl]
  | succ n ih =>
      simp only [weight]
      rw [ih (fun xs => f (false :: xs)) (fun xs => g (false :: xs))
        (fun xs hx => h (false :: xs) (by simp [hx]))]
      rw [ih (fun xs => f (true :: xs)) (fun xs => g (true :: xs))
        (fun xs hx => h (true :: xs) (by simp [hx]))]

theorem weightXorLe (n : Nat) (f g : List Bool → Bool) :
    weight n (fun xs => f xs ^^ g xs) ≤ weight n f + weight n g := by
  induction n generalizing f g with
  | zero =>
      cases hf : f [] <;> cases hg : g [] <;> simp [weight, hf, hg]
  | succ n ih =>
      have h0 := ih (fun xs => f (false :: xs)) (fun xs => g (false :: xs))
      have h1 := ih (fun xs => f (true :: xs)) (fun xs => g (true :: xs))
      simp only [weight]
      omega

theorem nonzeroRestriction (n : Nat) (f : List Bool → Bool)
    (h : ∀ xs, xs.length = n → f (false :: xs) = f (true :: xs))
    (hne : ∃ xs, xs.length = n+1 ∧ f xs = true) :
    ∃ xs, xs.length = n ∧ f (false :: xs) = true := by
  obtain ⟨xs, hx, hf⟩ := hne
  cases xs with
  | nil => simp at hx
  | cons a xs =>
      have hl : xs.length = n := by simpa using hx
      refine ⟨xs, hl, ?_⟩
      cases a
      · exact hf
      · rw [h xs hl]
        exact hf

-- Exact scaled Reed–Muller minimum-support inequality. Unlike a
-- truncated exponent statement, it also works when d exceeds n.
theorem supportBound (n d : Nat) (f : List Bool → Bool)
    (hd : degreeBound n d f)
    (hne : ∃ xs, xs.length = n ∧ f xs = true) :
    2^n ≤ 2^d * weight n f := by
  induction n generalizing d f with
  | zero =>
      obtain ⟨xs, hx, hf⟩ := hne
      cases xs with
      | nil =>
          change 2^0 ≤ 2^d * (if f [] then 1 else 0)
          rw [hf]
          change 1 ≤ (2 : Nat)^d * 1
          rw [Nat.mul_one]
          have hp : ∀ k : Nat, 1 ≤ (2 : Nat)^k := by
            intro k
            induction k with
            | zero => decide
            | succ k ih =>
                rw [Nat.pow_succ]
                omega
          exact hp d
      | cons a xs => simp at hx
  | succ n ih =>
      let f0 : List Bool → Bool := fun xs => f (false :: xs)
      let f1 : List Bool → Bool := fun xs => f (true :: xs)
      have equalCase (e : Nat) (hb : degreeBound n e f0)
          (he : ∀ xs, xs.length = n → f0 xs = f1 xs) :
          2^(n+1) ≤ 2^e * weight (n+1) f := by
        have hn0 : ∃ xs, xs.length = n ∧ f0 xs = true :=
          nonzeroRestriction n f he hne
        have h0 := ih e f0 hb hn0
        have hw := weightCongr n f0 f1 he
        change 2^(n+1) ≤ 2^e * (weight n f0 + weight n f1)
        rw [← hw, Nat.mul_add, Nat.pow_succ (2 : Nat) n]
        omega
      cases d with
      | zero =>
          change degreeBound n 0 f0 ∧
            (∀ xs, xs.length = n → f0 xs = f1 xs) at hd
          exact equalCase 0 hd.1 hd.2
      | succ d =>
          let diff : List Bool → Bool := fun xs => f0 xs ^^ f1 xs
          change degreeBound n (d+1) f0 ∧
            degreeBound n (d+1) f1 ∧ degreeBound n d diff at hd
          classical
          by_cases he : ∀ xs, xs.length = n → f0 xs = f1 xs
          · exact equalCase (d+1) hd.1 he
          · have hwit : ∃ xs, xs.length = n ∧ f0 xs ≠ f1 xs := by
              exact Classical.byContradiction (fun hh =>
                he (fun xs hl => Classical.byContradiction
                  (fun hn => hh ⟨xs, hl, hn⟩)))
            obtain ⟨xs, hl, hneq⟩ := hwit
            have hdiff : diff xs = true := by
              unfold diff
              revert hneq
              cases f0 xs <;> cases f1 xs <;> decide
            have h0 := ih d diff hd.2.2 ⟨xs, hl, hdiff⟩
            have hw := weightXorLe n f0 f1
            change 2^(n+1) ≤ 2^(d+1) * (weight n f0 + weight n f1)
            calc
              2^(n+1) = 2^n * 2 := Nat.pow_succ _ _
              _ ≤ (2^d * weight n diff) * 2 := Nat.mul_le_mul_right 2 h0
              _ = 2^(d+1) * weight n diff := by
                rw [Nat.pow_succ (2 : Nat) d]
                ac_rfl
              _ ≤ 2^(d+1) * (weight n f0 + weight n f1) :=
                Nat.mul_le_mul_left _ hw

def normalize {V : Type} (g : V → V → Bool) (o x y : V) : Bool :=
  (g x y ^^ g x o) ^^ g y o

theorem cutFromZero {V : Type} (g : V → V → Bool) (o x y : V)
    (h : normalize g o x y = false) :
    g x y = (g x o ^^ g y o) := by
  unfold normalize at h
  revert h
  cases g x y <;> cases g x o <;> cases g y o <;> decide

theorem cutTriangle (a b c : Bool) :
    (((a ^^ b) ^^ (b ^^ c)) ^^ (c ^^ a)) = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem cutRectangle (a b c d : Bool) :
    ((((a ^^ b) ^^ (b ^^ c)) ^^ (c ^^ d)) ^^ (d ^^ a)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- Equal rows of a zero-diagonal Boolean matrix form an independent set.
theorem equalRowZero {V : Type} (p : V → V → Bool) (x y : V)
    (diag : ∀ v, p v v = false)
    (h : ∀ z, p x z = p y z) : p x y = false :=
  (h y).trans (diag y)

theorem constantCutTriangle (a b c k : Bool) :
    (((a ^^ b ^^ k) ^^ (b ^^ c ^^ k)) ^^ (c ^^ a ^^ k)) = k := by
  cases a <;> cases b <;> cases c <;> cases k <;> decide

theorem constantCutRectangle (a b c d k : Bool) :
    ((((a ^^ b ^^ k) ^^ (b ^^ c ^^ k)) ^^ (c ^^ d ^^ k)) ^^
      (d ^^ a ^^ k)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> decide

#print axioms equalRowZero
#print axioms constantCutTriangle
#print axioms constantCutRectangle
#print axioms weightCongr
#print axioms weightXorLe
#print axioms nonzeroRestriction
#print axioms supportBound
#print axioms cutFromZero
#print axioms cutTriangle
#print axioms cutRectangle

end W163.PolynomialLift
