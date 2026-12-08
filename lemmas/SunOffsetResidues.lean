module
prelude
public import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases

/-! The modulo-eight test for all six primitive input classes. -/
public section
namespace SunOffsetResidues

inductive Scale where
  | unit | four | multiple
  deriving DecidableEq, BEq

def scale : Nat → Scale
  | 0 => .unit
  | 1 => .four
  | _ + 2 => .multiple

def digit : Scale → Nat
  | .unit => 1
  | .four => 4
  | .multiple => 0

theorem coefficient_mod (a : Nat) : 4^a % 8 = digit (scale a) := by
  cases a with
  | zero => decide
  | succ a =>
    cases a with
    | zero => decide
    | succ a =>
      have h : 4^(a+2) = 4^a * 16 := by rw [Nat.pow_add]
      change 4^(a+2) % 8 = 0
      rw [h,Nat.mul_mod]
      simp

theorem term_mod {base : Nat} (h : base%8=1) (a b : Nat) :
    (4^a*base^b)%8 = digit (scale a) := by
  have hb : base^b%8=1 := by rw [Nat.pow_mod, h, Nat.one_pow]
  rw [Nat.mul_mod, hb, Nat.mul_one, Nat.mod_mod, coefficient_mod]

theorem offset_mod (a b c d : Nat) :
    (4^a*9^b+4^c*25^d)%8 = (digit (scale a)+digit (scale c))%8 := by
  rw [Nat.add_mod, term_mod (base:=9) (by decide), term_mod (base:=25) (by decide)]

def normResidue (r : Nat) : Bool := [0,1,2,4,5].contains (r%8)

theorem norm_digit (x y : Nat) : normResidue (x^2+y^2) = true := by
  have h : ∀ u v : Fin 8, normResidue (u.val^2+v.val^2) = true := by decide
  specialize h ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨y%8,Nat.mod_lt _ (by decide)⟩
  change normResidue ((x%8)^2+(y%8)^2) = true at h
  unfold normResidue at h ⊢
  rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y]
  rw [Nat.add_mod] at h
  exact h

/-- Exactly these five residues occur; all can be realized with free
coordinates below eight. -/
theorem free_square_residues (r : Nat) :
    normResidue r = true ↔ ∃ x y : Fin 8, (x.val^2+y.val^2)%8 = r%8 := by
  have h : ∀ k : Fin 8, normResidue k.val = true ↔
      ∃ x y : Fin 8, (x.val^2+y.val^2)%8 = k.val := by decide
  simpa only [normResidue, Nat.mod_mod] using h ⟨r%8, Nat.mod_lt _ (by decide)⟩

def residual (r : Nat) (A C : Scale) : Nat := (r + 16 - digit A - digit C)%8

def allowed (r : Nat) (A C : Scale) : Bool := normResidue (residual r A C)

theorem residual_at_input {n a b c d : Nat} (fit : 4^a*9^b+4^c*25^d ≤ n) :
    (n-(4^a*9^b+4^c*25^d))%8 = residual (n%8) (scale a) (scale c) := by
  have hd (A : Scale) : digit A ≤ 4 := by cases A <;> decide
  have := hd (scale a)
  have := hd (scale c)
  have := offset_mod a b c d
  unfold residual
  omega

theorem representation_allowed {n a b c d x y : Nat}
    (rep : n = 4^a*9^b+4^c*25^d+x^2+y^2) :
    allowed (n%8) (scale a) (scale c) = true := by
  have ht : 4^a*9^b+4^c*25^d ≤ n := by omega
  have hxy : n-(4^a*9^b+4^c*25^d)=x^2+y^2 := by omega
  have h := residual_at_input (a:=a) (b:=b) (c:=c) (d:=d) ht
  have hn := norm_digit x y
  rw [hxy] at h
  unfold allowed normResidue
  rw [← h,Nat.mod_mod]
  exact hn

/-- Exact table. The entries in each row are ordered pairs of dyadic
exponent categories: 0 (unit), 1 (four), and at least 2 (multiple). -/
def table : Nat → List (Scale × Scale)
  | 1 | 5 => [(.unit,.four),(.unit,.multiple),(.four,.unit),(.four,.four),
               (.four,.multiple),(.multiple,.unit),(.multiple,.four),(.multiple,.multiple)]
  | 2 => [(.unit,.unit),(.unit,.four),(.unit,.multiple),(.four,.unit),(.four,.four),
          (.multiple,.unit),(.multiple,.multiple)]
  | 3 => [(.unit,.unit),(.unit,.multiple),(.multiple,.unit)]
  | 6 => [(.unit,.unit),(.unit,.four),(.unit,.multiple),(.four,.unit),(.four,.multiple),
          (.multiple,.unit),(.multiple,.four)]
  | 7 => [(.unit,.unit),(.unit,.four),(.four,.unit)]
  | _ => []

theorem table_exact {r : Nat} (hr : r=1 ∨ r=2 ∨ r=3 ∨ r=5 ∨ r=6 ∨ r=7) (A C : Scale) :
    (table r).contains (A,C) = allowed r A C := by
  rcases hr with h|h|h|h|h|h <;> subst r <;> cases A <;> cases C <;> decide

def degree (A C : Scale) : Nat :=
  2 + (if A = .multiple then 1 else 0) + (if C = .multiple then 1 else 0)

def topDegree : Nat → Nat
  | 1 | 2 | 5 => 4
  | 3 | 6 => 3
  | 7 => 2
  | _ => 0

theorem maximal_degree {r : Nat} (hr : r=1 ∨ r=2 ∨ r=3 ∨ r=5 ∨ r=6 ∨ r=7) (A C : Scale)
    (ha : allowed r A C = true) : degree A C ≤ topDegree r := by
  rcases hr with h|h|h|h|h|h <;> subst r <;> cases A <;> cases C <;> revert ha <;> decide

theorem leading_residual {r : Nat} (hr : r=1 ∨ r=2 ∨ r=3 ∨ r=5 ∨ r=6 ∨ r=7) (A C : Scale)
    (ha : allowed r A C = true) (hd : degree A C = topDegree r) :
    residual r A C = 1 ∨ residual r A C = 2 ∨ residual r A C = 5 := by
  rcases hr with h|h|h|h|h|h <;> subst r <;> cases A <;> cases C <;> revert ha hd <;> decide

/-- The number of leading ordered category pairs is 1,1,2,1,4,3 in
the six classes. The list has no repeated pair in any of these cases. -/
theorem leading_counts :
    [1,2,3,5,6,7].map (fun r =>
      ((table r).filter (fun pair => degree pair.1 pair.2 == topDegree r)).length)
    = [1,1,2,1,4,3] := by decide

end SunOffsetResidues
