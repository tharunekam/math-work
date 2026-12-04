import PairCheck
namespace W40PairMask
open W40Atoms W40PairCheck W40Reflection W40Coloring W40Rules

def encode : Atom → Nat
  | .inl (a, b, c) => a.val * 256 + b.val * 16 + c.val
  | .inr (k, a, b) => 4096 + k.val * 256 + a.val * 16 + b.val

theorem encode_injective : ∀ ⦃a b : Atom⦄, encode a = encode b → a = b := by
  intro first second heq
  rcases first with ⟨a, b, c⟩ | ⟨k, a, b⟩
  · rcases second with ⟨x, y, z⟩ | ⟨j, x, y⟩
    · dsimp [encode] at heq
      apply congrArg Sum.inl
      apply Prod.ext
      · apply Fin.ext
        change a.val = x.val
        omega
      · apply Prod.ext
        · apply Fin.ext
          change b.val = y.val
          omega
        · apply Fin.ext
          change c.val = z.val
          omega
    · dsimp [encode] at heq
      omega
  · rcases second with ⟨x, y, z⟩ | ⟨j, x, y⟩
    · dsimp [encode] at heq
      omega
    · dsimp [encode] at heq
      apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change k.val = j.val
        omega
      · apply Prod.ext
        · apply Fin.ext
          change a.val = x.val
          omega
        · apply Fin.ext
          change b.val = y.val
          omega

def code (l : Lit) := 2 * encode l.1 + l.2.toNat

theorem code_inj {a b : Lit} (he : code a = code b) : a = b := by
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  have values : encode a = encode b := by
    cases s <;> cases t <;> dsimp [code,Bool.toNat] at he <;> omega
  have eqab := encode_injective values
  subst b
  have signs : s = t := by
    cases s <;> cases t <;> dsimp [code,Bool.toNat] at he <;> first | rfl | omega
  subst t
  rfl

private theorem code_eq (a b : Lit) : decide (code a = code b) = decide (a=b) := by
  by_cases he : a=b
  · subst b; simp
  · have hn : code a ≠ code b := fun h => he (code_inj h)
    simp [he,hn]

def mark (m : Nat) (x : Lit) := (2 ^ code x) ||| m

def mask : List Lit → Nat
  | [] => 0
  | x::xs => mark (mask xs) x

theorem mask_spec (xs : List Lit) (p : Lit) :
    (mask xs).testBit (code p) = (xs.any fun k => decide (k=p)) := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih => simp only [mask,mark,Nat.testBit_or,Nat.testBit_two_pow,code_eq,ih,List.any_cons]

def rest (m : Nat) (c : List Lit) := c.filter fun p => !(m.testBit (code (p.1,!p.2)))

theorem rest_eq (xs c : List Lit) : rest (mask xs) c = remaining xs c := by
  simp only [rest,remaining,mask_spec]

def run (m : Nat) : List Nat → Bool
  | [] => false
  | i::is =>
    match row i with
    | none => false
    | some c =>
      match rest m c with
      | [] => true
      | [p] => run (mark m p) is
      | _ => false

theorem run_eq (is : List Nat) (xs : List Lit) : run (mask xs) is = replay xs is := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    cases e : row i with
    | none => simp [run,replay,e]
    | some c =>
      simp only [run,replay,e,rest_eq]
      cases f : remaining xs c with
      | nil => rfl
      | cons p ps =>
        cases ps with
        | nil => exact ih (p::xs)
        | cons _ _ => rfl

def checked (p q : Cube) (is : List Nat) :=
  run (mask (p.map statement ++ q.map turned)) is

theorem outcome {p q : Cube} {is : List Nat} (ok : checked p q is = true)
    (h : Coloring) (hp : Packet h) (hu : UnitsHold h fixedUnits)
    (hx : Holds h p) (hy : Holds (mirror h) q) : Outcome h :=
  W40PairCheck.outcome (by simpa only [checked,run_eq,W40PairCheck.checked] using ok) h hp hu hx hy

end W40PairMask
#print axioms W40PairMask.outcome
