import AffineClosure
import Mathlib.Data.Fin.VecNotation

/-!
# Farkas wire fixtures

The strict-zero fixture is the exact linear contradiction from cell 2,
node 18, recoded using the affine wire tags and one-based form references.
Its source tree SHA256 is 5225e2943b12d2ece8beea214c582cb078115f9d46aa190ef89faeed2418c09c.
The negative-total and split-index fixtures are independent small examples.
-/

namespace W22Vega13.AffineClosureWire

open QuadraticCertificate AffineClosure
open scoped BigOperators

def accepts {n : ℕ} (ctx : Context n) (bytes : List ℕ) : Bool :=
  match readClosure ctx bytes with
  | some ((kind, c), []) => AffineClosure.check ctx kind c
  | _ => false

theorem accepts_sound {n : ℕ} (ctx : Context n) (bytes : List ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hc : Valid ctx x)
    (h : accepts ctx bytes = true) : False := by
  cases hr : readClosure ctx bytes with
  | none => simp only [accepts, hr, Bool.false_eq_true] at h
  | some result =>
    obtain ⟨⟨kind, c⟩, rest⟩ := result
    cases rest with
    | nil => exact AffineClosure.checkClosure_sound ctx kind c x hx hs hc (by simpa only [accepts, hr] using h)
    | cons b bs => simp only [accepts, hr, Bool.false_eq_true] at h

def node18 : Context 13 :=
  [⟨![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], false⟩,
   ⟨![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], true⟩,
   ⟨![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩,
   ⟨![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2], true⟩,
   ⟨![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2], true⟩,
   ⟨![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2], true⟩,
   ⟨![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2], true⟩,
   ⟨![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2], true⟩,
   ⟨![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2], true⟩,
   ⟨![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2], true⟩,
   ⟨![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2], true⟩,
   ⟨![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2], true⟩,
   ⟨![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2], true⟩,
   ⟨![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2], true⟩,
   ⟨![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2], true⟩,
   ⟨![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2], true⟩,
   ⟨![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2], true⟩,
   ⟨![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3], true⟩,
   ⟨![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3], true⟩,
   ⟨![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3], true⟩,
   ⟨![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3], true⟩,
   ⟨![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3], true⟩,
   ⟨![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3], true⟩,
   ⟨![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3], true⟩,
   ⟨![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0], false⟩,
   ⟨![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0], false⟩,
   ⟨![1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1], true⟩,
   ⟨![-39, -39, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], false⟩,
   ⟨![-39, 11, 11, 11, -39, 11, 11, 11, 11, 11, 11, 11, 11], false⟩,
   ⟨![11, -39, -39, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], false⟩,
   ⟨![1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1], false⟩,
   ⟨![11, 11, 11, -39, -39, 11, 11, 11, 11, 11, 11, 11, 11], false⟩,
   ⟨![1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1], false⟩,
   ⟨![1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1], false⟩,
   ⟨![-1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1], false⟩,
   ⟨![-1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1], false⟩,
   ⟨![-1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1], false⟩,
   ⟨![-1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1], false⟩,
   ⟨![1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1], true⟩,
   ⟨![-1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1], false⟩,
   ⟨![1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, -1], true⟩]

def node18Bytes : List ℕ := [1, 6, 13, 2, 51, 1, 52, 1]

set_option maxRecDepth 12000 in
theorem node18_verified : accepts node18 node18Bytes = true := by decide +kernel

def weakPlus : Constraint 1 := ⟨fun _ => 1, false⟩
def weakMinus : Constraint 1 := ⟨fun _ => -1, false⟩
def strictPlus : Constraint 1 := ⟨fun _ => 1, true⟩

theorem negative_total_verified : accepts [weakMinus] [0, 2, 1, 1] = true := by decide +kernel
example : accepts [weakPlus,weakMinus] [1, 4, 1, 1, 2, 1] = false := by decide
example : accepts (pushAfter 0 [weakPlus,weakMinus] strictPlus) [1, 4, 1, 1, 2, 1] = true := by decide
example : (pushAfter 1 [weakPlus,weakPlus] strictPlus).map Constraint.strict = [false,true] := by decide
example : (pushAfter 1 [weakPlus] strictPlus).map Constraint.strict = [false,true] := by decide
example : accepts [weakMinus] [0, 2, 1, 1, 19] = false := by decide

#print axioms accepts_sound
#print axioms node18_verified
#print axioms negative_total_verified

end W22Vega13.AffineClosureWire
