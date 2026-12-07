module
prelude
public import Init.Omega
public import Init.RCases
public import Init.Data.Nat.Div.Basic
public import Init.Data.Int.Lemmas

@[expose] public section

namespace Erdos28.FivePacking

structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

abbrev B : Nat := 536870912
abbrev C : Nat := 4096

theorem radix_eq : B = 2^29 := by decide

def bounded (u : Five Nat) : Prop :=
  u.a ≤ 8191 ∧ u.b ≤ 8191 ∧ u.c ≤ 8191 ∧ u.d ≤ 8191 ∧ u.e ≤ 8191

def sum (u : Five Nat) : Nat := u.a + u.b + u.c + u.d + u.e

def dotNat (u v : Five Nat) : Nat := u.a*v.a + u.b*v.b + u.c*v.c + u.d*v.d + u.e*v.e

/-- First coordinate occupies the lowest radix digit. -/
def forward (b : Nat) (u : Five Nat) : Nat :=
  u.a + b*(u.b + b*(u.c + b*(u.d + b*u.e)))

/-- First coordinate occupies the highest radix digit. -/
def reverse (b : Nat) (v : Five Nat) : Nat :=
  v.e + b*(v.d + b*(v.c + b*(v.b + b*v.a)))

def P (u : Five Nat) : Nat := forward B u
def Q (v : Five Nat) : Nat := reverse B v

private def c0 (u v : Five Nat) : Nat := u.a*v.e
private def c1 (u v : Five Nat) : Nat := u.a*v.d + u.b*v.e
private def c2 (u v : Five Nat) : Nat := u.a*v.c + u.b*v.d + u.c*v.e
private def c3 (u v : Five Nat) : Nat := u.a*v.b + u.b*v.c + u.c*v.d + u.d*v.e
private def c5 (u v : Five Nat) : Nat := u.b*v.a + u.c*v.b + u.d*v.c + u.e*v.d
private def c6 (u v : Five Nat) : Nat := u.c*v.a + u.d*v.b + u.e*v.c
private def c7 (u v : Five Nat) : Nat := u.d*v.a + u.e*v.b
private def c8 (u v : Five Nat) : Nat := u.e*v.a

private def low (b : Nat) (u v : Five Nat) : Nat :=
  c0 u v + b*(c1 u v + b*(c2 u v + b*c3 u v))

private def high (b : Nat) (u v : Five Nat) : Nat :=
  c5 u v + b*(c6 u v + b*(c7 u v + b*c8 u v))

/- The polynomial identity keeps every coefficient above the selected digit in one term. -/
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
private theorem product_split (b : Nat) (u v : Five Nat) :
    forward b u * reverse b v =
      low b u v + b^4*(dotNat u v + b*high b u v) := by
  simp only [forward,reverse,low,high,dotNat,c0,c1,c2,c3,c5,c6,c7,c8,
    Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul]
  simp only [Nat.mul_left_comm,Nat.mul_comm] <;> omega

private theorem term_le (x y : Nat) (hx : x ≤ 8191) (hy : y ≤ 8191) :
    x*y ≤ 67092481 := Nat.mul_le_mul hx hy

private theorem digit_bounds (u v : Five Nat) (hu : bounded u) (hv : bounded v) :
    c0 u v < B ∧ c1 u v < B ∧ c2 u v < B ∧ c3 u v < B ∧ dotNat u v < B := by
  obtain ⟨ua,ub,uc,ud,ue⟩ := hu
  obtain ⟨va,vb,vc,vd,ve⟩ := hv
  have haa := term_le u.a v.a ua va
  have hab := term_le u.a v.b ua vb
  have hac := term_le u.a v.c ua vc
  have had := term_le u.a v.d ua vd
  have hae := term_le u.a v.e ua ve
  have hbb := term_le u.b v.b ub vb
  have hbc := term_le u.b v.c ub vc
  have hbd := term_le u.b v.d ub vd
  have hbe := term_le u.b v.e ub ve
  have hcc := term_le u.c v.c uc vc
  have hcd := term_le u.c v.d uc vd
  have hce := term_le u.c v.e uc ve
  have hdd := term_le u.d v.d ud vd
  have hde := term_le u.d v.e ud ve
  have hee := term_le u.e v.e ue ve
  simp only [c0,c1,c2,c3,dotNat,B]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Extract the middle coefficient. Each of the lower four coefficients is smaller than the radix. -/
theorem extracted_eq_dot (u v : Five Nat) (hu : bounded u) (hv : bounded v) :
    (P u * Q v / B^4) % B = dotNat u v := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := digit_bounds u v hu hv
  have lower : low B u v < B^4 := by
    change c0 u v + 536870912*(c1 u v + 536870912*(c2 u v + 536870912*c3 u v)) <
      83076749736557242056487941267521536
    change c0 u v < 536870912 at h0
    change c1 u v < 536870912 at h1
    change c2 u v < 536870912 at h2
    change c3 u v < 536870912 at h3
    omega
  have pos : 0 < B^4 := by decide
  change (forward B u * reverse B v / B^4) % B = dotNat u v
  rw [product_split, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lower, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4]

def centeredDot (u v : Five Nat) : Int :=
  ((u.a : Int) - C)*((v.a : Int) - C) + ((u.b : Int) - C)*((v.b : Int) - C) +
  ((u.c : Int) - C)*((v.c : Int) - C) + ((u.d : Int) - C)*((v.d : Int) - C) +
  ((u.e : Int) - C)*((v.e : Int) - C)

/-- Recover the ordinary integer dot product of the five coordinates after subtracting the shift. -/
theorem centered_dot (u v : Five Nat) (hu : bounded u) (hv : bounded v) :
    centeredDot u v =
      (((P u * Q v / B^4) % B : Nat) : Int) -
        (C : Int)*((sum u : Int) + (sum v : Int)) + 5*(C : Int)^2 := by
  rw [extracted_eq_dot u v hu hv]
  have const : 5*(C : Int)^2 = 83886080 := by decide
  rw [const]
  simp only [centeredDot, dotNat, sum, Int.natCast_add, Int.natCast_mul, C,
    Int.sub_mul,Int.mul_sub,Int.mul_add]
  omega

#print axioms extracted_eq_dot
#print axioms centered_dot

end Erdos28.FivePacking
