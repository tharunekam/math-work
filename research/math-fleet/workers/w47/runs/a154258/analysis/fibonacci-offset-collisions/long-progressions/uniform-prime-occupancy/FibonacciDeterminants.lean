import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

namespace A154258.ProgressionOccupancy

abbrev Point := ℤ × ℤ
def plus (a b : Point) : Point := (a.1+b.1,a.2+b.2)
def minus (a b : Point) : Point := (a.1-b.1,a.2-b.2)
def det (a b : Point) : ℤ := a.1*b.2-a.2*b.1
def dot (a : Point) (x y : ℤ) : ℤ := a.1*x+a.2*y

def row : ℕ → Point
  | 0 => (1,0)
  | 1 => (0,1)
  | n+2 => plus (row n) (row (n+1))

theorem coordinates (s k : ℕ) :
    dot (row k) (Nat.fib s) (Nat.fib (s+1)) = (Nat.fib (s+k):ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [row,dot]
  | one => simp [row,dot]
  | more k ih jh =>
    change dot (plus (row k) (row (k+1))) _ _ = _
    have h := Nat.fib_add_two (n:=s+k)
    rw [show s+(k+2)=s+k+2 by omega,h,Nat.cast_add,←ih,
      show s+k+1=s+(k+1) by omega,←jh]
    simp only [dot,plus]
    ring

private theorem alternating (i : ℕ) : det (row i) (row (i+1))=(-1:ℤ)^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    change det (row (i+1)) (plus (row i) (row (i+1)))=_
    rw [pow_succ,←ih]
    simp only [det,plus]
    ring

theorem minor (i k : ℕ) : det (row i) (row (i+k))=(-1:ℤ)^i*(Nat.fib k:ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [det]
  | one => simpa only [Nat.fib_one,Nat.cast_one,mul_one] using alternating i
  | more k ih jh =>
    rw [show i+(k+2)=i+k+2 by omega,show row (i+k+2)=plus (row (i+k)) (row (i+k+1)) from rfl,
      Nat.fib_add_two,Nat.cast_add,mul_add,←ih,←jh]
    simp only [det,plus,Nat.add_assoc]
    ring

def triangle (a b c : Point) := det (minus b a) (minus c a)

theorem triangle_formula (i a c : ℕ) : triangle (row i) (row (i+a)) (row (i+a+c)) =
    (-1:ℤ)^i*((-1:ℤ)^a*(Nat.fib c:ℤ)-(Nat.fib (a+c):ℤ)+(Nat.fib a:ℤ)) := by
  have area (p q r : Point) : triangle p q r=det q r-det p r+det p q := by
    dsimp [triangle,minus,det]
    ring
  rw [area,minor (i+a) c,show i+a+c=i+(a+c) by omega,minor i (a+c),minor i a,pow_add]
  ring

/-- The divisibility uses the original coprime consecutive Fibonacci pair, for arbitrary d. -/
theorem divisor_of_three_equal {d s : ℕ} (p q r : Point)
    (sameQ : (d:ℤ) ∣ dot q (Nat.fib s) (Nat.fib (s+1)) - dot p (Nat.fib s) (Nat.fib (s+1)))
    (sameR : (d:ℤ) ∣ dot r (Nat.fib s) (Nat.fib (s+1)) - dot p (Nat.fib s) (Nat.fib (s+1))) :
    (d:ℤ) ∣ triangle p q r := by
  let x : ℤ := Nat.fib s
  let y : ℤ := Nat.fib (s+1)
  let u : ℤ := Nat.gcdA (Nat.fib s) (Nat.fib (s+1))
  let v : ℤ := Nat.gcdB (Nat.fib s) (Nat.fib (s+1))
  have bez : x*u+y*v=1 := by
    have h := Nat.gcd_eq_gcd_ab (x:=Nat.fib s) (y:=Nat.fib (s+1))
    rw [show Nat.gcd (Nat.fib s) (Nat.fib (s+1))=1 from Nat.fib_coprime_fib_succ s] at h
    exact h.symm
  obtain ⟨k,hk⟩ := sameQ
  obtain ⟨l,hl⟩ := sameR
  change dot q x y-dot p x y=(d:ℤ)*k at hk
  change dot r x y-dot p x y=(d:ℤ)*l at hl
  refine ⟨(k*(r.2-p.2)-l*(q.2-p.2))*u+((q.1-p.1)*l-(r.1-p.1)*k)*v,?_⟩
  calc
    triangle p q r = triangle p q r*(x*u+y*v) := by rw [bez,mul_one]
    _ = _ := by
      simp only [triangle,det,minus,dot] at hk hl ⊢
      linear_combination ((r.2-p.2)*u-(r.1-p.1)*v)*hk +
        ((q.1-p.1)*v-(q.2-p.2)*u)*hl

#print axioms coordinates
#print axioms minor
#print axioms triangle_formula
#print axioms divisor_of_three_equal
end A154258.ProgressionOccupancy
