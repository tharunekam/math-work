module

public import Init.Grind
public import Init.Omega

public section

namespace Erdos132.EisensteinTernary

abbrev Site := Int × Int

/-- The norm in the basis 1, ω, with ω²+ω+1=0. -/
def normSq (x y : Site) : Int :=
  (x.1-y.1)^2 - (x.1-y.1)*(x.2-y.2) + (x.2-y.2)^2

def digit (x : Site) : Int := (x.1+x.2)%3

/-- Remove the least significant residue and divide by 1−ω. -/
def shift (x : Site) : Site :=
  let q := (x.1+x.2-digit x)/3
  (x.1-digit x-q,q)

def address : Nat → Site → List Int
  | 0, _ => []
  | k+1, x => digit x :: address k (shift x)

def tritAt : Nat → Site → Int
  | 0, x => digit x
  | k+1, x => tritAt k (shift x)

theorem trit_range (k : Nat) (x : Site) : 0 ≤ tritAt k x ∧ tritAt k x < 3 := by
  induction k generalizing x with
  | zero => dsimp [tritAt,digit]; omega
  | succ k ih => exact ih (shift x)

def order (n : Nat) : Nat :=
  if n>0 ∧ n%3=0 then order (n/3)+1 else 0
termination_by n
decreasing_by omega

def grade (z : Int) := order z.toNat

private theorem grade_mul_three (z : Int) (pos : 0<z) : grade (z*3)=grade z+1 := by
  unfold grade
  rw [order]
  have hm : (z*3).toNat>0 ∧ (z*3).toNat%3=0 := by omega
  have hd : (z*3).toNat/3=z.toNat := by omega
  simp only [if_pos hm,hd]

theorem norm_nonnegative (x y : Site) : 0 ≤ normSq x y := by
  have h : 2*normSq x y=(x.1-y.1)^2+(x.2-y.2)^2+((x.1-y.1)-(x.2-y.2))^2 := by
    unfold normSq
    grind
  have hx := Int.sq_nonneg (x.1-y.1)
  have hy := Int.sq_nonneg (x.2-y.2)
  have hxy := Int.sq_nonneg ((x.1-y.1)-(x.2-y.2))
  omega

private theorem norm_shift (x y : Site) (same : digit x=digit y) :
    normSq x y=normSq (shift x) (shift y)*3 := by
  have coords (z : Site) : z.1 = digit z + (shift z).1 + (shift z).2 ∧
      z.2 = 2*(shift z).2-(shift z).1 := by dsimp [shift,digit]; omega
  have hx := coords x
  have hy := coords y
  have h1 : x.1-y.1 = ((shift x).1-(shift y).1)+((shift x).2-(shift y).2) := by omega
  have h2 : x.2-y.2 = 2*((shift x).2-(shift y).2)-((shift x).1-(shift y).1) := by omega
  unfold normSq
  rw [h1,h2]
  grind

private theorem sq_mod_three (z : Int) (nz : z%3 ≠ 0) : z^2%3=1 := by
  have hs : z%3=1 ∨ z%3=2 := by omega
  rcases hs with h | h
  · have d : z=3*(z/3)+1 := by omega
    have eq : z^2=3*(3*(z/3)^2+2*(z/3))+1 := by grind
    omega
  · have d : z=3*(z/3)+2 := by omega
    have eq : z^2=3*(3*(z/3)^2+4*(z/3)+1)+1 := by grind
    omega

private theorem grade_zero (x y : Site) (diff : digit x≠digit y) : grade (normSq x y)=0 := by
  let u := x.1-y.1
  let v := x.2-y.2
  have nz : (u+v)%3 ≠ 0 := by unfold digit at diff; dsimp [u,v]; omega
  have rem := sq_mod_three (u+v) nz
  have eq : normSq x y=(u+v)^2-3*(u*v) := by unfold normSq; dsimp [u,v]; grind
  have nn := norm_nonnegative x y
  unfold grade
  rw [order]
  apply if_neg
  omega

/-- The exponent of 3 in an Eisenstein squared distance is the first position
at which the two sites have distinct base-(1−ω) digits. -/
theorem grade_iff (k : Nat) (x y : Site) (hne : normSq x y≠0) :
    grade (normSq x y)=k ↔ address k x=address k y ∧ tritAt k x≠tritAt k y := by
  induction k generalizing x y with
  | zero =>
    by_cases eq : digit x=digit y
    · have q := norm_shift x y eq
      have nz : normSq (shift x) (shift y) ≠ 0 := fun h => hne (by simp [q,h])
      have pos : 0 < normSq (shift x) (shift y) := by
        have := norm_nonnegative (shift x) (shift y)
        omega
      have g := grade_mul_three (normSq (shift x) (shift y)) pos
      rw [q]
      simpa [address,tritAt,eq] using (show ¬grade (normSq (shift x) (shift y)*3)=0 by omega)
    · simp [address,tritAt,eq,grade_zero x y eq]
  | succ k ih =>
    by_cases eq : digit x=digit y
    · have q := norm_shift x y eq
      have nz : normSq (shift x) (shift y) ≠ 0 := fun h => hne (by simp [q,h])
      have pos : 0 < normSq (shift x) (shift y) := by
        have := norm_nonnegative (shift x) (shift y)
        omega
      have g := grade_mul_three (normSq (shift x) (shift y)) pos
      simpa [address,tritAt,eq,q,g] using ih (shift x) (shift y) nz
    · simp [address,tritAt,eq,grade_zero x y eq]

end Erdos132.EisensteinTernary

#print axioms Erdos132.EisensteinTernary.grade_iff
