module
prelude
public import Init
public section

namespace Erdos132.SpectrumIrreducibility

def eval (coeffs : List Int) (x : Int) : Int :=
  match coeffs with
  | [] => 0
  | c :: cs => c + x * eval cs x

theorem eval_mod (cs : List Int) (x p : Int) :
    eval cs x % p = eval cs (x % p) % p := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [eval]
    calc
      (c + x * eval cs x) % p =
          (c % p + (x * eval cs x) % p) % p := Int.add_emod ..
      _ = (c % p + (x % p * (eval cs (x % p) % p)) % p) % p := by
        rw [Int.mul_emod x, ih]
      _ = (c % p + ((x % p) * eval cs (x % p)) % p) % p := by
        rw [Int.mul_emod (x % p) (eval cs (x % p)), Int.emod_emod]
      _ = (c + (x % p) * eval cs (x % p)) % p := (Int.add_emod ..).symm

def AllMissing (cs : List Int) (p : Nat) : Prop :=
  ∀ i : Fin p, eval cs (i.val : Int) % (p : Int) ≠ 0

instance (cs : List Int) (p : Nat) : Decidable (AllMissing cs p) :=
  inferInstanceAs (Decidable (∀ i : Fin p, eval cs (i.val : Int) % (p : Int) ≠ 0))

theorem no_integer_root (cs : List Int) (p : Nat) (hp : 0 < p)
    (checked : AllMissing cs p) (x : Int) : eval cs x ≠ 0 := by
  have hp' : (0 : Int) < p := by omega
  have lo := Int.emod_nonneg x (show (p : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos x hp'
  let i : Fin p := ⟨(x % (p : Int)).toNat, by omega⟩
  have cast : (i.val : Int) = x % (p : Int) := by
    change ((x % (p : Int)).toNat : Int) = _
    omega
  have hn := checked i
  rw [cast, ← eval_mod] at hn
  intro h
  exact hn (by simp [h])

/-- Comparing the coefficients of two monic quadratic integer factors of a
quartic with constant coefficient one. -/
theorem quartic_middle (a b c d : Int) (constant : b*d=1) :
    a*d+b*c=a+c ∨ a*d+b*c= -(a+c) := by
  by_cases pos : 0 ≤ b
  · have hb := Int.eq_one_of_mul_eq_one_right pos constant
    subst b
    have hd : d=1 := by simpa using constant
    subst d
    left
    grind
  · have negprod : (-b)*(-d)=1 := by simpa using constant
    have hb := Int.eq_one_of_mul_eq_one_right (show 0 ≤ -b by omega) negprod
    have eb : b= -1 := by omega
    subst b
    have ed : d= -1 := by grind
    subst d
    right
    grind

theorem noRoot0 (x : Int) : eval [1, -4, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot1 (x : Int) : eval [-3, 9, -6, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot2 (x : Int) : eval [12, -9, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot3 (x : Int) : eval [1, -3, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot4 (x : Int) : eval [3, -5, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot5 (x : Int) : eval [-1, -3, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot6 (x : Int) : eval [2, -6, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot7 (x : Int) : eval [4, -8, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot8 (x : Int) : eval [1, -16, 20, -8, 1] x ≠ 0 :=
  no_integer_root _ 3 (by decide) (by decide) x

theorem noRoot9 (x : Int) : eval [-1, 9, -6, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot10 (x : Int) : eval [1, -12, 19, -8, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot11 (x : Int) : eval [2, -4, 1] x ≠ 0 :=
  no_integer_root _ 3 (by decide) (by decide) x

theorem noRoot12 (x : Int) : eval [13, -10, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot13 (x : Int) : eval [1, -7, 14, -8, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot14 (x : Int) : eval [18, -10, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot15 (x : Int) : eval [8, -12, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot16 (x : Int) : eval [1, -8, 14, -7, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot17 (x : Int) : eval [4, -1, 1] x ≠ 0 :=
  no_integer_root _ 7 (by decide) (by decide) x

theorem noRoot18 (x : Int) : eval [5, -5, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot19 (x : Int) : eval [9, -4, 1] x ≠ 0 :=
  no_integer_root _ 11 (by decide) (by decide) x

theorem noRoot20 (x : Int) : eval [8, -8, 1] x ≠ 0 :=
  no_integer_root _ 3 (by decide) (by decide) x

theorem noRoot21 (x : Int) : eval [13, -8, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot22 (x : Int) : eval [12, -12, 1] x ≠ 0 :=
  no_integer_root _ 7 (by decide) (by decide) x

theorem noRoot23 (x : Int) : eval [-1, 5, -6, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot24 (x : Int) : eval [-1, 6, -5, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot25 (x : Int) : eval [-1, 3, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot26 (x : Int) : eval [9, -7, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot27 (x : Int) : eval [-9, -4, 1] x ≠ 0 :=
  no_integer_root _ 5 (by decide) (by decide) x

theorem noRoot28 (x : Int) : eval [-81, 81, -18, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noRoot29 (x : Int) : eval [5, -10, 1] x ≠ 0 :=
  no_integer_root _ 3 (by decide) (by decide) x

theorem noRoot30 (x : Int) : eval [-7, 14, -7, 1] x ≠ 0 :=
  no_integer_root _ 2 (by decide) (by decide) x

theorem noQuadraticPair0 (a b c d : Int) (h : b*d=1) (tr : a+c = (-8 : Int)) :
    a*d+b*c ≠ (-16 : Int) := by
  rcases quartic_middle a b c d h with h₁ | h₂ <;> omega

theorem noQuadraticPair1 (a b c d : Int) (h : b*d=1) (tr : a+c = (-8 : Int)) :
    a*d+b*c ≠ (-12 : Int) := by
  rcases quartic_middle a b c d h with h₁ | h₂ <;> omega

theorem noQuadraticPair2 (a b c d : Int) (h : b*d=1) (tr : a+c = (-8 : Int)) :
    a*d+b*c ≠ (-7 : Int) := by
  rcases quartic_middle a b c d h with h₁ | h₂ <;> omega

theorem noQuadraticPair3 (a b c d : Int) (h : b*d=1) (tr : a+c = (-7 : Int)) :
    a*d+b*c ≠ (-8 : Int) := by
  rcases quartic_middle a b c d h with h₁ | h₂ <;> omega

end Erdos132.SpectrumIrreducibility
#print axioms Erdos132.SpectrumIrreducibility.no_integer_root
#print axioms Erdos132.SpectrumIrreducibility.quartic_middle
#print axioms Erdos132.SpectrumIrreducibility.noQuadraticPair0
