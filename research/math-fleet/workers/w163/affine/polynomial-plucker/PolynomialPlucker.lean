import Lean
namespace W163.PolynomialPlucker

def cubeParity : Nat → (List Bool → Bool) → Bool
  | 0, f => f []
  | n+1, f => cubeParity n (fun xs => f (false :: xs)) ^^
      cubeParity n (fun xs => f (true :: xs))

def ignores : Nat → (List Bool → Bool) → Prop
  | 0, f => ∀ xs, f (false :: xs) = f (true :: xs)
  | i+1, f => ignores i (fun xs => f (false :: xs)) ∧
      ignores i (fun xs => f (true :: xs))

theorem xorSelf (a : Bool) : (a ^^ a) = false := by
  cases a <;> decide

theorem xorInterchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem missingParity (n i : Nat) (f : List Bool → Bool)
    (hi : i < n) (h : ignores i f) : cubeParity n f = false := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      change ∀ xs, f (false :: xs) = f (true :: xs) at h
      have he : (fun xs => f (false :: xs)) = (fun xs => f (true :: xs)) :=
        funext h
      simp only [cubeParity, he, xorSelf]
    | succ i =>
      change ignores i (fun xs => f (false :: xs)) ∧
        ignores i (fun xs => f (true :: xs)) at h
      have hi' : i < n := by omega
      have hl := ih i (fun xs => f (false :: xs)) hi' h.1
      have hr := ih i (fun xs => f (true :: xs)) hi' h.2
      simp only [cubeParity, hl, hr, xorSelf]

theorem xorLinear (n : Nat) (f g : List Bool → Bool) :
    cubeParity n (fun xs => f xs ^^ g xs) =
      (cubeParity n f ^^ cubeParity n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [cubeParity, ih]
    exact xorInterchange _ _ _ _

theorem constantZero (n : Nat) : cubeParity n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cubeParity, ih, xorSelf]

theorem parityMany (n : Nat) (fs : List (List Bool → Bool))
    (h : ∀ f ∈ fs, cubeParity n f = false) :
    cubeParity n (fun xs => fs.foldr (fun f b => f xs ^^ b) false) = false := by
  induction fs with
  | nil => exact constantZero n
  | cons f fs ih =>
    have hf := h f (by simp)
    have ht : ∀ g ∈ fs, cubeParity n g = false := by
      intro g hg
      exact h g (by simp [hg])
    simp only [List.foldr, xorLinear, hf, ih ht, xorSelf]

#print axioms xorSelf
#print axioms xorInterchange
#print axioms missingParity
#print axioms xorLinear
#print axioms constantZero
#print axioms parityMany
end W163.PolynomialPlucker
