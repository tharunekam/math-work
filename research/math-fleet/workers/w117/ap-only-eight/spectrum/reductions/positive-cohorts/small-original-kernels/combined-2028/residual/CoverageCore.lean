import Init

/-! Conditional composition of signed Green-17 case exclusions. Input literals use the original one-based DIMACS numbering. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W117Coverage

abbrev Cube := List (Nat × Bool)

def Holds (f : Nat → Bool) : Cube → Prop
  | [] => True
  | x :: xs => f x.1 = x.2 ∧ Holds f xs

inductive Tree where
  | leaf (index : Nat)
  | split (cell : Nat) (red blue : Tree)

structure Group where
  signedPrefix : Cube
  tree : Tree
  entries : List (Nat × Cube)

def verify (src : List Cube) : Tree → Cube → Bool
  | .leaf i, g =>
    match src[i]? with
    | some c => decide (c = g)
    | none => false
  | .split v red blue, g =>
    verify src red ((v,true) :: g) && verify src blue ((v,false) :: g)

theorem verify_sound (f : Nat → Bool) (src : List Cube)
    (hsrc : ∀ i c, src[i]? = some c → ¬ Holds f c) (t : Tree) :
    ∀ g, verify src t g = true → ¬ Holds f g := by
  induction t with
  | leaf i =>
    intro g ok m
    cases h : src[i]? with
    | none => simp [verify, h] at ok
    | some c =>
      have eq : c = g := by simpa [verify, h] using ok
      exact hsrc i c h (by simpa [eq] using m)
  | split v red blue ip iq =>
    intro g ok m
    have both : verify src red ((v,true) :: g) = true ∧
        verify src blue ((v,false) :: g) = true := by
      simpa only [verify, Bool.and_eq_true_iff] using ok
    cases hv : f v with
    | false => exact iq _ both.2 ⟨hv, m⟩
    | true => exact ip _ both.1 ⟨hv, m⟩

def verifyGroups (src : List Cube) : List Group → Bool
  | [] => true
  | b :: bs => verify src b.tree b.signedPrefix && verifyGroups src bs

theorem groups_sound (f : Nat → Bool) (src : List Cube)
    (hsrc : ∀ i c, src[i]? = some c → ¬ Holds f c) (gs : List Group) :
    verifyGroups src gs = true → ∀ b ∈ gs, ¬ Holds f b.signedPrefix := by
  induction gs with
  | nil => simp
  | cons b bs ih =>
    intro ok item hi
    have both : verify src b.tree b.signedPrefix = true ∧ verifyGroups src bs = true := by
      simpa only [verifyGroups, Bool.and_eq_true_iff] using ok
    rcases List.mem_cons.mp hi with eq | rest
    · subst item
      exact verify_sound f src hsrc b.tree b.signedPrefix both.1
    · exact ih both.2 item rest

theorem holds_tail (f : Nat → Bool) (p g : Cube) : Holds f (p ++ g) → Holds f g := by
  induction p with
  | nil => exact fun h => h
  | cons x xs ih => exact fun h => ih h.2

def increasingFrom (prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (prev < x) && increasingFrom x xs

def increasing : List Nat → Bool
  | [] => true
  | x :: xs => increasingFrom x xs

end W117Coverage
